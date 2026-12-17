import Erdos137.ClassSplit

namespace Erdos137
namespace ClassRange

/-- Balanced inclusive traversal. An insufficient depth fails closed. -/
def scan (good : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, lo, hi => if lo ≤ hi then lo == hi && good lo else true
  | depth+1, lo, hi =>
    if hi ≤ lo then (hi < lo : Bool) || good lo
    else
      let mid := (lo+hi)/2
      scan good depth lo mid && scan good depth (mid+1) hi

theorem scanSound (good : ℕ → Bool) (depth lo hi : ℕ)
    (h : scan good depth lo hi = true) (x : ℕ) (hl : lo ≤ x) (hu : x ≤ hi) :
    good x = true := by
  induction depth generalizing lo hi with
  | zero =>
    rw [scan, ite_eq_left (hl.trans hu), Bool.and_eq_true, beq_iff_eq] at h
    rw [show x = lo by omega]
    exact h.2
  | succ d ih =>
    rw [scan] at h
    split at h
    · rw [Bool.or_eq_true, decide_eq_true_eq] at h
      rw [show x = lo by omega]
      exact h.resolve_left (by omega)
    · rw [Bool.and_eq_true] at h
      by_cases hm : x ≤ (lo+hi)/2
      · exact ih _ _ h.1 hl hm
      · exact ih _ _ h.2 (by omega) hu

/-- Intersect the progression r+m*i with an inclusive interval. -/
def progression (lo hi m r : ℕ) (good : ℕ → Bool) : Bool :=
  if hi < r then true else
    let l := lo/m
    let u := (hi-r)/m
    scan (fun i => let x := r+m*i; decide (x < lo) || good x)
      ((u-l).log2+1) l u

theorem progressionSound (lo hi m r : ℕ) (good : ℕ → Bool)
    (h : progression lo hi m r good = true) (x : ℕ)
    (hl : lo ≤ x) (hu : x ≤ hi) (hr : x%m = r) : good x = true := by
  have he := Nat.mod_add_div x m
  rw [hr] at he
  have h₁ : lo/m ≤ x/m := Nat.div_le_div_right hl
  have h₂ : x/m ≤ (hi-r)/m := by
    by_cases hm : m = 0
    · simp [hm]
    apply (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr
    rw [Nat.mul_comm]
    omega
  unfold progression at h
  rw [ite_eq_right (by omega : ¬hi < r)] at h
  have hs := scanSound _ _ _ _ h (x/m) h₁ h₂
  simp only [he, Bool.or_eq_true, decide_eq_true_eq] at hs
  exact hs.resolve_left (by omega)

/-- Repeated squaring with one fuel unit per exponent bit. -/
def powAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | d+1, b, k =>
    let z := powAux m d (b*b%m) (k/2)
    if k%2 = 0 then z else b*z%m

theorem powAuxSound (m d b k : ℕ) (hk : k < 2^d) :
    powAux m d b k ≡ b^k [MOD m] := by
  induction d generalizing b k with
  | zero =>
    rw [pow_zero] at hk
    simp [powAux,show k = 0 by omega,Nat.ModEq]
  | succ d ih =>
    rw [pow_succ] at hk
    have he := (ih (b*b%m) (k/2) (by omega)).trans ((Nat.mod_modEq (b*b) m).pow (k/2))
    rw [← pow_two, ← pow_mul, pow_two b] at he
    rw [powAux]
    split
    · rwa [show 2*(k/2) = k by omega] at he
    · have hh := (Nat.mod_modEq (b*powAux m d (b*b%m) (k/2)) m).trans (he.mul_left b)
      rwa [← pow_succ',show 2*(k/2)+1 = k by omega] at hh

def powMod (b k m : ℕ) : ℕ := powAux m (k.log2+1) b k % m

theorem powModEq (b k m : ℕ) : powMod b k m = b^k % m :=
  powAuxSound m _ b k Nat.lt_log2_self

end ClassRange

/-- A zero hint requests a divisibility or Euler exclusion. A positive hint
supplies one root and the checker traverses both residue classes. -/
def classRangeCheck (A lo hi p : ℕ) (good : ℕ → Bool) (r : ℕ) : Bool :=
  if r = 0 then
    A%p == 0 || !(ClassRange.powMod (p-A%p) ((p-1)/2) p == 1)
  else
    let m := p^3
    decide (r < m) && ((A*r^2+1)%m == 0) &&
      ClassRange.progression lo hi m r good &&
      ClassRange.progression lo hi m (m-r) good

theorem classRangeSound (A lo hi p : ℕ) (good : ℕ → Bool) (r : ℕ)
    (h : classRangeCheck A lo hi p good r = true) (hp : p.Prime) (hp5 : 5 ≤ p)
    (x : ℕ) (hl : lo ≤ x) (hu : x ≤ hi) (hx : p^3 ∣ A*x^2+1) : good x = true := by
  unfold classRangeCheck at h
  split at h
  · simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne,
      ClassRange.powModEq] at h
    rcases h with hd|he
    · exact ((classUnits A x p hp hx).1 (Nat.dvd_of_mod_eq_zero hd)).elim
    · exact (classNoRoot A p hp hp5 he x hx).elim
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨hr,ht⟩,hpos⟩,hneg⟩ := h
    rcases classResidues A x r p hp hp5 hx (Nat.dvd_of_mod_eq_zero ht) hr with he|he
    · exact ClassRange.progressionSound _ _ _ _ _ hpos x hl hu he
    · exact ClassRange.progressionSound _ _ _ _ _ hneg x hl hu he

-- A slice of the A=125 row. The 6-mask allows exactly 1 and 5.
example : classRangeCheck 125 37 5000 7
    (fun x => decide (x % 6 ≠ 1 ∧ x % 6 ≠ 5) ||
      [671,701,1357,1387,2729,2759,3415,3445,4787,4817].contains x) 15 = true := by
  decide +kernel

example : classRangeCheck 125 1 336413832 11 (fun _ => false) 0 = true := by
  decide +kernel

-- Complete p=347 branch of the first split row in class_count.py.
private def trial (n p : ℕ) : Bool := (n%p == 0) && !(n%(p*p) == 0)

private theorem trialSound (n p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hw : Weak n) (h : trial n p = true) : False := by
  simp only [trial, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at h
  have hd := hw p hp hp5 (Nat.dvd_of_mod_eq_zero h.1)
  rw [pow_two] at hd
  exact h.2 (Nat.mod_eq_zero_of_dvd hd)

set_option maxRecDepth 4000 in
example (x : ℕ) (hl : 1 ≤ x) (hu : x ≤ 336413832) (hm : x%6 = 1 ∨ x%6 = 5)
    (hd : 347^3 ∣ 125*x^2+1) (hmn : Weak (125*x^2-1)) (hpl : Weak (125*x^2+1)) : False := by
  let primes : List ℕ := [7,11,19,29,79]
  let good := fun t : ℕ => decide (t%6 ≠ 1 ∧ t%6 ≠ 5) ||
    primes.any (fun p => trial (125*t^2-1) p || trial (125*t^2+1) p)
  have hc : classRangeCheck 125 1 336413832 347 good 39629923 = true := by
    unfold good primes
    decide +kernel
  have hh := classRangeSound _ _ _ _ good _ hc (by decide +kernel) (by decide) x hl hu hd
  simp only [good, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hh
  rcases hh with h|⟨p,hp,hs⟩
  · omega
  have ht : ∀ p ∈ primes, Nat.Prime p ∧ 5 ≤ p := by unfold primes; decide +kernel
  obtain ⟨hp',hp5⟩ := ht p hp
  rcases hs with h|h
  · exact trialSound _ _ hp' hp5 hmn h
  · exact trialSound _ _ hp' hp5 hpl h

end Erdos137
