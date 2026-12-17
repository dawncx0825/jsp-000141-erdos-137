import UpChebEdgeOffset
import UpTensorWidth
import UpTensorJetPositive
namespace Erdos137.Calibration.Edge.Menu
open NumberField Finset Erdos137.Scalar.Frame Polar Real Module
open scoped Classical BigOperators
noncomputable section
variable {K α β σ : Type} [Field K] [NumberField K] {G n : ℕ}
  (C : Menu K α β σ G n) (d : History G σ)
  (M : Fin G → Factor K n) {B : ℝ}

def maxCredit (p : Fin G) :=
  ∑ u ∈ C.R.U, if C.R.pos u = p then
    ∑ a ∈ C.R.slots u, (C.N:ℝ) * (C.R.D u a).len else 0

theorem credit_nonneg (p : Fin G) (j : Fin n) : 0 ≤ C.credit d p j := by
  unfold credit
  refine sum_nonneg fun u _ => ?_
  split
  · exact sum_nonneg fun a _ => mul_nonneg (Nat.cast_nonneg _) (C.R.D u a).len_pos.le
  exact le_rfl

theorem credit_cap (p : Fin G) (j : Fin n) : C.credit d p j ≤ C.maxCredit p := by
  unfold credit maxCredit
  refine sum_le_sum fun u hu => ?_
  split
  · exact sum_le_sum fun a ha => mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (C.order d u hu a ha j)) (C.R.D u a).len_pos.le
  exact le_rfl

set_option maxHeartbeats 1000000 in
theorem jet_le (hu : ∀ i, IsUnit (M i)) (p : Fin G) (j : Fin n) :
    localJet (m:=fun _ => n) M (C.ledger d) C.N p j ≤ (n:ℝ) * C.maxCredit p := by
  have h := single_le_sum (f:=localJet (m:=fun _ => n) M (C.ledger d) C.N p)
    (fun i _ => localJet_nonneg (m:=fun _ => n) M (C.ledger d) C.N p i) (mem_univ j)
  rw [localJet_total (m:=fun _ => n) M (C.ledger d) C.N hu (C.order d),
    ← localJet_total (m:=fun _ : Fin G => n) (fun _ => 1) (C.ledger d) C.N (fun _ => isUnit_one)
      (C.order d)] at h
  refine h.trans ?_
  simpa using sum_le_sum (s:=univ) (fun i _ =>
    (C.jet_credit d (fun _ => 1) p rfl i).le.trans (C.credit_cap d p i))

variable (L : Fin G → ℝ)

def floorRate (p : Fin G) :=
  (finrank ℚ K:ℝ) * log (L p) - (n:ℝ) * C.maxCredit p

def rateCap (p : Fin G) :=
  max (-C.floorRate L p) ((∑ j, ∑ τ, C.weight τ p j) - ((n:ℝ)-1)*C.floorRate L p)

variable (hu : ∀ i, IsUnit (M i)) (hb : 1 ≤ B)
    (hm : ∀ i k (τ : K →ₐ[ℚ] ℂ) l, ‖τ (M i k l:K)‖ ≤ B)
    (hl : ∀ p, 0 < L p)
    (hw : ∀ τ p j, invCap K n B * (n * L p) ≤ exp (C.weight τ p j))

include hw in
theorem wide (τ : K →+* ℂ) (p : Fin G) (j : Fin n) :
    invCap K n B * (n * L p) ≤ C.scale d τ p j :=
  (hw τ p j).trans (Real.exp_le_exp.mpr
    (le_add_of_nonneg_right (div_nonneg (C.credit_nonneg d p j) (by positivity))))

include hu hb hm hl hw in
theorem local_floor (p : Fin G) (j : Fin n) :
    C.floorRate L p ≤ localRate (m:=fun _ => n) M (C.ledger d) C.N (C.scale d) p j := by
  refine sub_le_sub ?_ (C.jet_le d M hu p j)
  have ht (τ : K →+* ℂ) : log (L p) ≤ gamma (m:=fun _ => n) M (C.scale d) τ p j := by
    rw [Real.log_le_iff_le_exp (hl p)]
    exact length_lower (m:=fun _ => n) M (C.scale d) hu hb hm (C.scale_pos d)
      τ p (hl p).le (C.wide d L hw τ p) j
  simpa only [sum_const, card_univ, Embeddings.card, nsmul_eq_mul] using
    sum_le_sum (s:=univ) fun τ _ => ht τ

include hu hb hm hl hw in
theorem rate_bound (p : Fin G) (j : Fin n) :
    |localRate (m:=fun _ => n) M (C.ledger d) C.N (C.scale d) p j| ≤ C.rateCap L p := by
  let f := localRate (m:=fun _ => n) M (C.ledger d) C.N (C.scale d) p
  have hs : ∑ j, f j = ∑ j, ∑ τ, C.weight τ p j := by
    unfold f
    rw [localRate_total M _ _ _ (fun _ => 1) hu (fun _ => isUnit_one)
      (C.scale_pos d) (C.order d)]
    exact sum_congr rfl fun i _ => C.rate_one d _ p rfl i
  have low : ∀ i, C.floorRate L p ≤ f i := C.local_floor d M L hu hb hm hl hw p
  have h := single_le_sum (f:=fun i => f i - C.floorRate L p)
    (fun i _ => sub_nonneg.mpr (low i)) (mem_univ j)
  rw [sum_sub_distrib,hs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  change |f j| ≤ _
  refine abs_le.mpr ⟨?_,le_max_of_le_right ?_⟩
  · exact neg_le.mp (le_max_of_le_left (neg_le_neg (low j)))
  linarith only [h]

def priceCap (k : ℕ) :=
  |∑ τ, (log (C.r τ) - log k)| + ∑ p, C.rateCap L p

include hu hb hm hl hw in
theorem expected_bound (k : ℕ) (w : Fin G → Fin n) :
    |expected (m:=fun _ => n) M (C.ledger d) C.N C.r (C.scale d) k w| ≤ C.priceCap L k := by
  rw [separate_rates]
  exact (abs_add_le _ _).trans (add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun p _ => C.rate_bound d M L hu hb hm hl hw p (w p))))

end
end Erdos137.Calibration.Edge.Menu
#print axioms Erdos137.Calibration.Edge.Menu.jet_le
#print axioms Erdos137.Calibration.Edge.Menu.expected_bound
