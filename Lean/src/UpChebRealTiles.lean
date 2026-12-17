import UpChebRealCycle
import UpChebRealOrdering

namespace Erdos137.Scalar.Frame.Cold.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Real
open Erdos137.PrimeSplit Erdos137.Up.Calendar
open scoped Classical BigOperators
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {G : ℕ}

def padded (G : ℕ) (I : Band) : Band :=
  ⟨(Erdos137.Up.Calendar.pad G).z*I.lo,I.hi/(Erdos137.Up.Calendar.pad G).z,mul_pos (Erdos137.Up.Calendar.pad G).pos I.pos,
    ((Erdos137.Up.Calendar.pad G).left I).lt.trans (I.lt.trans ((Erdos137.Up.Calendar.pad G).right I).lt)⟩

theorem padded_log (G : ℕ) (I : Band) : log (padded G I).lo = log I.lo - eps G ∧
    log (padded G I).hi = log I.lo + I.len + eps G := by
  change log ((Erdos137.Up.Calendar.pad G).z*I.lo) = _ ∧ log (I.hi/(Erdos137.Up.Calendar.pad G).z) = _
  rw [log_mul (Erdos137.Up.Calendar.pad G).pos.ne' I.pos.ne',log_div I.hi_pos.ne' (Erdos137.Up.Calendar.pad G).pos.ne',
    Band.len_eq,Erdos137.Up.Calendar.pad,log_exp]
  constructor <;> ring

theorem padded_len (G : ℕ) (I : Band) :
    (padded G I).len = I.len + 2*eps G := by
  rw [Band.len_eq,(padded_log G I).1,(padded_log G I).2]
  ring

theorem tile_cover {n : ℕ} (D : Fin n → Band) (b : Fin n → ℝ) (l : ℝ)
    (phase : ∀ i, Hits (log v.resPrime.val) (eps G/10) (log (D i).lo - b i))
    (span : ∀ x ∈ Set.Ico l (l+log v.resPrime.val), ∃ i, b i ≤ x ∧ x < b i + (D i).len)
    (r : ℝ) (hr : 0 < r) :
    ∃ (i : Fin n) (m : ℤ), (v.resPrime.val:ℝ)^m*r ∈ padded G (D i) := by
  have hp : 1 < (v.resPrime.val:ℝ) := by exact_mod_cast v.resPrime.property.one_lt
  have hp' := zero_lt_one.trans hp
  obtain ⟨m,hm⟩ := (existsUnique_add_zsmul_mem_Ico (Real.log_pos hp) (log r) l).exists
  rw [zsmul_eq_mul] at hm
  obtain ⟨i,hl,hu⟩ := span _ hm
  obtain ⟨j,hj⟩ := phase i
  have hx := mul_pos (zpow_pos hp' (m+j)) hr
  refine ⟨i,m+j,?_⟩
  rw [Band.mem_iff,← log_le_log_iff (padded G (D i)).pos hx,
    ← log_lt_log_iff hx (padded G (D i)).hi_pos,log_mul (zpow_pos hp' _).ne' hr.ne',
    log_zpow,Int.cast_add,(padded_log G _).1,(padded_log G _).2]
  constructor <;> linarith [(abs_le.mp hj).1,(abs_le.mp hj).2,eps_pos G]

namespace Alphabet
variable {ι : Type} {ix : ι → Type} [∀ j, Fintype (ix j)]
    (s : ∀ j, Step v (ix j)) {κ t : ℝ} (he : v.e = 1) (hf : v.f = 1)
    {n : (j : ι) → ix j → ℕ}
    (D : (j : ι) → (i : ix j) → Fin (n j i) → Band)
    (b : (j : ι) → (i : ix j) → Fin (n j i) → ℝ)
    (l : (j : ι) → ix j → ℝ)
    (phase : ∀ j i k, Hits (log v.resPrime.val) (eps G/10) (log (D j i k).lo - b j i k))
    (span : ∀ j i, ∀ x ∈ Set.Ico (l j i) (l j i + log v.resPrime.val),
      ∃ k, b j i k ≤ x ∧ x < b j i k + (D j i k).len)
    (low : ∀ j i k, t * (padded G (D j i k)).hi ≤ κ * log v.resPrime.val)

def completion : Tiles s κ t where
  e := he
  f := hf
  n := n
  B := fun j i k => padded G (D j i k)
  cover := fun j i => tile_cover (D j i) (b j i) (l j i) (phase j i) (span j i)
  low := low

theorem completion_budget (j : ι) (i : ix j)
    (h : ∑ k, (D j i k).len = log v.resPrime.val) :
    ∑ k, ((completion s he hf D b l phase span low).B j i k).len =
      log v.resPrime.val + n j i * (2*eps G) := by
  change ∑ k : Fin (n j i), (padded G (D j i k)).len = _
  simp only [padded_len,sum_add_distrib,h,sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul]

end Alphabet
end
end Erdos137.Scalar.Frame.Cold.Prior
#print axioms Erdos137.Scalar.Frame.Cold.Prior.Alphabet.completion_budget
