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
    assert all(source_hashes[k]==v for k,v in spec['source_sha256'].items()), 'Source hash mismatch'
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
    text=run(['lake','env','lean','verification/ExactTarget.lean'],'exact-target.log')
    groups=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',text,re.S)
    axioms={x.strip() for g in groups for x in g.split(',') if x.strip()}
    allowed={'propext','Classical.choice','Quot.sound'}
    assert re.search("'"+re.escape(spec['declaration'])+"' (?:depends on axioms:|does not depend on any axioms)",text)
    assert axioms<=allowed, f'Unexpected axioms: {axioms-allowed}'
    assert "declaration uses 'sorry'" not in text
    if not args.skip_replay:
        run(['lake','env','leanchecker','--fresh','--verbose','Research'],'kernel-replay.log')
    result={'accepted':True,'exact_target':'Research.Question','declaration':spec['declaration'],
            'theorem_declaration_checked':True,'constant':spec['constant'],'explicit_constant_checked':True,
            'bound_declaration':spec['bound_declaration'],'axioms':sorted(axioms),'allowed_axioms':sorted(allowed),
            'fresh_kernel_replay':not args.skip_replay,'source_sha256':source_hashes,'steps':steps,
            'kernel_scope':'Replays using the pinned Lean kernel implementation, including all imports; not a different proof assistant.'}
    (out/'result.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({k:result[k] for k in ['accepted','declaration','axioms','fresh_kernel_replay']}))
if __name__=='__main__': main()
