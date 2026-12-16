"""Build the whole proof, check the exact theorem/axioms, and replay the kernel."""
from pathlib import Path
import argparse, hashlib, json, os, re, subprocess, sys

ROOT = Path(__file__).resolve().parents[1]
def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--skip-replay',action='store_true')
    args=parser.parse_args()
    spec=json.loads((ROOT/'proof-manifest.json').read_text())
    out=ROOT/'verification'; out.mkdir(exist_ok=True)
    source_hashes={p.relative_to(ROOT).as_posix():hashlib.sha256(p.read_bytes()).hexdigest()
                   for p in [ROOT/'Research.lean',*sorted((ROOT/'Research').rglob('*.lean'))]}
    assert source_hashes == spec['source_sha256'], 'Source hash mismatch'
    extra = ['Research.Compact.' + name for name in (
        'Uniform.proper_compression_sixteen_thirds', 'Multipartite.exact_two',
        'Sharp6.proper_compression_6t_plus_5', 'Sharp6.proper_compression_asymptotic',
        'Sharp6.combined_proper_compression_5_all',
        'Sharp6.combined_proper_compression_asymptotic_4t_sharp',
        'Sharp6.treedepth_proper_compression_6t_minus_1',
        'Sharp6.treedepth_combined_proper_compression_5t',
        'Improved5UpTo9.proper_compression_5_le_9',
        'LowerBound.point_budget_lower_bound', 'LowerBound.total_budget_lower_bound',
        'ForestExact2.exact_tight_treewidth_le_one', 'ExactVCDimAndSeparation.ball_vcdim_exact',
        'BridgeFrontier.proper_split_budget_two_t_lower_bound')]
    steps=[]
    def run(command,name):
        p=subprocess.run(command,cwd=ROOT,text=True,encoding='utf-8',errors='replace',capture_output=True)
        (out/name).write_text(p.stdout+p.stderr,encoding='utf-8')
        steps.append({'command':command,'exit_code':p.returncode,'log':name})
        if p.returncode: raise RuntimeError(f'{command} failed; see verification/{name}')
        return p.stdout+p.stderr
    run(['lake','build'],'build.log')
    audit=out/'ExactTarget.lean'
    audit.write_text('import Research\nimport Lean\n'
        'set_option autoImplicit false\n'
        'example : _root_.Research.Question := _root_.'+spec['declaration']+'\n'
        'example (n t : Nat) (hn : 1 ≤ n) (G : Research.Graph n) (tw : Research.TreewidthAtMost G t) : Research.HasProperCompression G ('+str(spec['constant'])+'*(t+1)) := by\n'
        '  apply _root_.'+spec['bound_declaration']+'\n  all_goals assumption\n'
        'run_elab do\n  match ← Lean.getConstInfo `'+spec['declaration']+' with\n'
        '  | .thmInfo _ => pure ()\n  | _ => throwError "Expected a theorem declaration"\n'
        '#print axioms '+spec['declaration']+'\n#print axioms '+spec['bound_declaration']+'\n',encoding='utf-8')
    with audit.open('a', encoding='utf-8') as f:
        for name in extra:
            f.write(f'#check {name}\n#print axioms {name}\n')
    text=run(['lake','env','lean','verification/ExactTarget.lean'],'exact-target.log')
    groups=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',text,re.S)
    axioms={x.strip() for g in groups for x in g.split(',') if x.strip()}
    allowed={'propext','Classical.choice','Quot.sound'}
    for name in [spec['declaration'], spec['bound_declaration'], *extra]:
        assert re.search("'"+re.escape(name)+r"'\s+(?:depends on axioms:|does not depend on any axioms)",text), name
    assert axioms<=allowed, f'Unexpected axioms: {axioms-allowed}'
    assert "declaration uses 'sorry'" not in text
    if not args.skip_replay:
        run(['lake','env','leanchecker','--fresh','--verbose','Research'],'kernel-replay.log')
    result={'accepted':True,'exact_target':'Research.Question','declaration':spec['declaration'],
            'theorem_declaration_checked':True,'constant':spec['constant'],'explicit_constant_checked':True,
            'bound_declaration':spec['bound_declaration'],'axioms':sorted(axioms),'allowed_axioms':sorted(allowed),
            'fresh_kernel_replay':not args.skip_replay,'source_sha256':source_hashes,'steps':steps,
            'kernel_scope':'Replays using the pinned Lean kernel implementation, including all imports; not a different proof assistant.'}
    result['additional_declarations'] = extra
    (out/'result.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({k:result[k] for k in ['accepted','declaration','axioms','fresh_kernel_replay']}))
if __name__=='__main__': main()
