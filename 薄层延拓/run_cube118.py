from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import os,subprocess,sys,time
exe=Path(sys.argv[1]).resolve()
parts=int(sys.argv[2]) if len(sys.argv)>2 else min(8,os.cpu_count() or 1)
if not 1<=parts<=10015:raise ValueError("parallelism must be between 1 and 10015")
def check(i):
 r=subprocess.run([str(exe),str(i),str(parts)],text=True,capture_output=True,check=True)
 records={}
 for line in r.stdout.splitlines():
  if line.startswith('profile '):
   a=line.split()
   profile=tuple(map(int,a[1:5]));records[profile]=(int(a[6]),int(a[8]),int(a[10]))
 if len(records)!=19 or f'Verified all 19 profiles in part {i} of {parts}.' not in r.stdout:raise ValueError('incomplete checker output')
 return records
with ThreadPoolExecutor(max_workers=parts) as pool:results=list(pool.map(check,range(parts)))
for shape in sorted(results[0]):
 vals=[r[shape] for r in results]
 print(shape, 'triples',sum(x[0] for x in vals),'slabs',sum(x[1] for x in vals),'exterior bound',max(x[2] for x in vals))
print('All parts passed. A 60-point half permits at most 30 in the opposite half.')
