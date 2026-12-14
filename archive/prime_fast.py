"""Fast base-2 test with bundled OpenSSL, used only for candidate discovery."""
from pathlib import Path
import ctypes as C
from ctypes import c_int as I, c_void_p as P, c_char_p as S
import sys
lib=C.CDLL(str(Path(sys.executable).parent/'DLLs'/'libcrypto-3-x64.dll'))
def func(name,ret,*args):
 f=getattr(lib,name)
 f.restype=ret; f.argtypes=args
 return f
new=func('BN_new',P)
ctx=func('BN_CTX_new',P)()
parse=func('BN_bin2bn',P,S,I,P)
expo=func('BN_mod_exp',I,P,P,P,P,P)
one=func('BN_is_one',I,P)
a,b,n,r=new(),new(),new(),new()
assert parse(b'\2',1,a)
def test(p):
 k=(p.bit_length()+7)//8
 if not parse(p.to_bytes(k,'big'),k,n):raise ValueError('bad p')
 if not parse((p-1).to_bytes(k,'big'),k,b):raise ValueError('bad exponent')
 if not expo(r,a,b,n,ctx):raise ValueError('mod exp failed')
 return one(r)==1
if __name__=='__main__':
 from time import perf_counter as clock
 for sz in [400,600,740,800,1024,1520,2048]:
  t=clock()
  for i in range(100):
   p=(1<<sz)-1-2*i
   v=test(p)
   if i<2:assert v==(pow(2,p-1,p)==1)
  print(sz,(clock()-t)*10)
