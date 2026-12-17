import Erdos137.Stride
import Erdos137.WindowCheck

namespace Erdos137

def stridePass (a p u d v e : ℕ) : ℕ :=
  if 17 ≤ p ∧ windowPrime p = true ∧ (20449*u)%p=1 ∧ (20449*v)%(p*p)=1 ∧
      1680265 ≤ p*2^d ∧ 1680265 ≤ p*p*2^e then
    ((2^1680265-1) ^^^ tile (marks a p u 14) p d) |||
      tile (marks a (p*p) v 14) (p*p) e
  else 2^1680265-1

def strideRest (a : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ) → ℕ
  | [] => 2^1680265-1
  | (p,u,d,v,e)::xs => stridePass a p u d v e &&& strideRest a xs

end Erdos137
