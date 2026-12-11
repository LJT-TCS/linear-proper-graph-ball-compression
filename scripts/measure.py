"""Recompute source-size measures, counting every transitive local proof import."""
from pathlib import Path
import hashlib,json,zipfile
from comment_filter import strip_comments

ROOT=Path(__file__).resolve().parents[1]

def measure(module,read):
    seen={}
    def visit(name):
        if name in seen:return
        rel=name.replace('.','/')+'.lean';body=read(rel);source=body.decode('utf-8-sig')
        code=strip_comments(source)
        seen[name]={'file':rel,'bytes':len(body),'lines':len(source.splitlines()),
                    'nonblank_code_lines':sum(bool(x.strip()) for x in code.splitlines()),
                    'code_characters':sum(len(x.strip()) for x in code.splitlines()),
                    'sha256':hashlib.sha256(body).hexdigest()}
        for line in code.splitlines():
            if line.strip().startswith('import '):
                for dep in line.strip()[7:].split():
                    if dep.startswith('Research'):visit(dep)
    visit(module)
    keys=['bytes','lines','nonblank_code_lines','code_characters']
    return {'proof_only':{k:sum(x[k] for x in seen.values() if x['file'].startswith('Research/Proofs/')) for k in keys},
            'dependencies':seen}

def main():
    expected=json.loads((ROOT/'proof-metrics.json').read_text())
    candidate=measure(expected['candidate']['module'],lambda p:(ROOT/p).read_bytes())
    with zipfile.ZipFile(ROOT/'baseline-k20.zip') as archive:
        baseline=measure(expected['baseline']['module'],archive.read)
    for name,actual in [('candidate',candidate),('baseline',baseline)]:
        assert actual['proof_only']==expected[name]['proof_only'],name+' count mismatch'
        assert actual['dependencies']==expected[name]['dependencies'],name+' dependency/hash mismatch'
    print(json.dumps({'accepted':True,'baseline':baseline['proof_only'],'candidate':candidate['proof_only']},indent=2))
if __name__=='__main__':main()
