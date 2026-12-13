"""Re-run on local data. Run from a directory with names.gz and lts/*.json.
Write only aggregate counts. No catalogue data are distributed."""
import glob,re,gzip,json,collections,hashlib
def oe():
    for line in gzip.open('names.gz','rt'):
        if re.match(r'^A\d{6} ',line):yield line[:7],line[8:].strip()
def left():
    seen=set()
    for name in sorted(glob.glob('lts/*.json')):
        with open(name) as f:
            for x in json.load(f)['items']:
                if x['id'] not in seen:
                    seen.add(x['id'])
                    yield x['id'],x['title']+' '+x['excerpt'],x['kind']
def screen():
    band={
      'digit restrictions': [r'bitwise|binary|ternary|binary expansion|ones in|digits?',r'greedy|smallest (?:unused|positive|nonnegative)|lexicographically|disjoint|previous term|preceding term'],
      'knight constraints':[r'knight',r'board|digits?|binary|greedy|moves?|sequence'],
      'order ideals':[r'down.?set|order ideal|antichain|sperner|boolean lattice|boolean poset'],
      'matchings':[r'\bmatching(?:s)?\b|term rank|vertex cover|biregular|hall.s theorem|permanent of'],
      'matching and products':[r'\bmatching(?:s)?\b|term rank|vertex cover|biregular|hall.s theorem',r'kronecker|tensor|direct product|bipartite|multigraph|cartesian product'],
      'information theory':[r'channel capacity|zero.error|information theor|shannon capacity|permutation code|orbit(?:al)? code|coding theor'],
      'swaps and matrices':[r'involution|swap|exchang|interchang',r'rows?|columns?|matri(?:ces|x)|bipartite|colour|color'],
      'additive bases':[r'additive bas[ei]s|sums? of (?:at most )?(?:two|three|2|3) (?:terms|members|elements)|basis of order'],
      'greedy sets':[r'greedy|lexicographic',r'permutation|distinct|sequence|subset|basis|greedy algorithm']}
    pat={k:list(map(re.compile,v)) for k,v in band.items()}
    for tag,gen in [('Left to Solve',left()),('OEIS names',oe())]:
        counter=collections.Counter();kind=collections.Counter();digest=hashlib.sha256()
        for z in gen:
            s=z[1].lower();counter['records']+=1
            if len(z)==3:kind[z[2]]+=1
            digest.update((z[0]+'\t'+z[1]+'\n').encode('utf-8','surrogatepass'))
            hits=[k for k,ps in pat.items() if all(p.search(s) for p in ps)]
            counter.update(hits);counter['union']+=bool(hits)
        print(tag,dict(counter),dict(kind),digest.hexdigest(),flush=True)
if __name__=='__main__':screen()
