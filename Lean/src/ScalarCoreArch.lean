import ScalarCellMass
import ScalarArch
import GeomMoments

namespace Erdos137.Scalar
open Erdos137.Relative Erdos137.Mixed Real Finset
noncomputable section

namespace Arch
variable {S E : Type} [Fintype E] (G : Arch S E)

/-- The exchange defect is identically zero on edges with a common
tag. Only the reflected intervals need to be estimated. -/
def offMass := ∑ e, G.κ e *
  (if G.same e then 0 else G.a (G.l e) * G.a (G.z e))

theorem off_error (r w : ℕ) :
    4*(r:ℝ)^2 * G.error r w ≤ index (2*(r*w)) * G.offMass := by
  rw [error,offMass,mul_sum,mul_sum]
  apply sum_le_sum
  intro e _
  cases h : G.same e
  · have h₁ := mul_le_mul_of_nonneg_left
      (surcharge_bound false _ _ (G.ha (G.l e)) (G.ha (G.z e)) r w) (G.hk e)
    simp only [Bool.false_eq_true,ite_false]
    linarith only [h₁]
  · simp [surcharge]

variable [Fintype S]
theorem off_budget (r w : ℕ) (hr : 0 < r) :
    let n := 2*(r*w)
    ((n:ℝ)+1)*n^2*G.traceForm + G.exchange r w ≤
      G.target n + (G.offMass/(4*(r:ℝ)^2))*index n := by
  intro n
  have h : G.error r w ≤ G.offMass/(4*(r:ℝ)^2)*index n := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity : 0 < 4*(r:ℝ)^2)).mpr
    rw [mul_comm,mul_comm G.offMass]
    exact G.off_error r w
  rw [exact_exchange,target,← add_assoc]
  exact add_le_add_right h _
end Arch

namespace Core
variable {G : Type} [Fintype G] {X : ℕ} (σ : G → G)

/-- The two orientations of an unordered edge each carry half of its
coefficient. The first Boolean records equal vs reflected labels. -/
abbrev Edge (G : Type) (X : ℕ) := Bool × G × Bool × Cell X × Cell X

def graph (X : ℕ) : Arch (BandSlot G X) (Edge G X) where
  l e := (e.2.1,e.2.2.1,e.2.2.2.1)
  z e := (if e.1 then e.2.1 else σ e.2.1,e.2.2.1,e.2.2.2.2)
  same := Prod.fst
  diag s := diag s.2.2
  κ e := if e.1 then gap e.2.2.2.1 e.2.2.2.2 else reflect e.2.2.2.1 e.2.2.2.2
  hk e := by split; exact gap_nonneg ..; exact reflect_nonneg ..
  t := bandTrace
  a := bandOrder
  ha s := by unfold bandOrder; split; exact Nat.cast_nonneg _; exact le_rfl

def trace (X : ℕ) := same (X:=X) cellT - reflection (X:=X) cellT

theorem trace_eq (X : ℕ) :
    (graph σ X).traceForm = 2*Fintype.card G*trace X := by
  simp only [Arch.traceForm,graph,Fintype.sum_prod_type,Fintype.sum_bool,bandTrace,trace,
    same,reflection,Bool.false_eq_true,ite_false,ite_true,sum_const,card_univ,nsmul_eq_mul,
    Fintype.card_bool,Nat.cast_ofNat]
  ring

theorem signed_eq (hx : 9 ≤ X) :
    (graph σ X).signedForm = (Fintype.card G:ℝ)*archCost := by
  rw [← charges_eq,← same_marked hx,← reflection_marked hx]
  simp only [Arch.signedForm,graph,Fintype.sum_prod_type,Fintype.sum_bool,bandOrder,
    same,reflection,Bool.false_eq_true,ite_false,ite_true,zero_pow (by decide : 2 ≠ 0),
    mul_zero,neg_zero,sum_const_zero,add_zero,sum_const,card_univ,nsmul_eq_mul,
    mul_neg,← neg_add,sum_neg_distrib]
  ring

theorem off_eq (hx : 9 ≤ X) :
    (graph σ X).offMass = (Fintype.card G:ℝ)*(pairCharge/2) := by
  rw [← reflection_marked hx]
  simp only [Arch.offMass,graph,Fintype.sum_prod_type,Fintype.sum_bool,bandOrder,
    reflection,Bool.false_eq_true,ite_false,ite_true,mul_zero,sum_const_zero,add_zero,
    zero_add,sum_const,card_univ,nsmul_eq_mul]

end Core
end
end Erdos137.Scalar
