import GeomRealNode
import GeomLink

/- The label-wise node evaluated on the actual centered signal.
   Its local energy plus the noise trace is the term M in price_cost. -/
noncomputable section
namespace Erdos137.Relative.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice Finset NumberField Erdos137.Trace Real Matrix Hermite
open scoped Classical Matrix BigOperators ComplexConjugate
variable {E : Type} [Field E] [NumberField E] {X : Type} {A : Env X}

namespace Pieces
variable (J : Pieces E) (σ : E →+* ℂ) {κ d : ℝ}

def split (hk : 0 < κ) (hd : 0 < d) : ((J.classes σ hk).endpoint hd).Split where
  pos := J.positive σ
  mono := by
    intro i j hij hi
    by_contra hj
    rw [Spacing.Lines.Classes.later] at hij
    have ho : J.rightEnd κ σ i ≤ J.leftEnd κ σ j := (J.lines σ hk).ordered i j hij
    simp only [rightEnd,leftEnd,ite_eq_left hi,ite_eq_right hj] at ho
    exact (not_le.mpr (lt_trans (neg_neg_of_pos (div_pos hk (J.band j).pos))
      (div_pos hk (J.band i).pos))) ho

theorem L_eq (hk : 0 < κ) (hd : 0 < d) (i : Fin J.N) :
    (J.split σ hk hd).L i i = J.ldiag σ hk d i := by
  simp only [Endpoint.Split.L,Endpoint.Split.tail,Matrix.of_apply,iff_self,ite_true,
    Endpoint.factor_diag,Spacing.Lines.Classes.forward_pivot,Spacing.Lines.Classes.backward_pivot]
  rfl

theorem U_eq (hk : 0 < κ) (hd : 0 < d) (i : Fin J.N) :
    (J.split σ hk hd).U i i = J.udiag σ hk d i := by
  simp only [Endpoint.Split.U,Endpoint.Split.take,Matrix.of_apply,iff_self,ite_true,
    Endpoint.back_diag,Spacing.Lines.Classes.forward_pivot,Spacing.Lines.Classes.backward_pivot]
  rfl

def centered [Finite X] (f : X → 𝓞 E) (x : X) : Vec (Fin J.N) :=
  letI := Fintype.ofFinite X
  fun i => σ (J.label i (f x : E)) - (𝔼 y : X, σ (J.label i (f y : E)))

theorem coherent [Finite X] (hk : 0 < κ) (hd : 0 < d) (f : X → 𝓞 E) (x : X) :
    (J.split σ hk hd).Coherent (J.centered σ f x) := by
  let : Fintype X := Fintype.ofFinite X
  intro i j h
  change J.related σ i j at h
  change if J.positive σ i ↔ J.positive σ j then _ else _
  by_cases he : J.label i = J.label j
  · have hp : J.positive σ i ↔ J.positive σ j := by unfold positive; rw [he]
    rw [ite_eq_left hp]
    simp [centered,he]
  · have hc := h.resolve_left he
    have hn : ¬ (J.positive σ i ↔ J.positive σ j) := by
      rw [J.opposite σ he hc]
      tauto
    rw [ite_eq_right hn]
    simp [centered,hc,expect,NNRat.smul_def]

end Pieces

namespace Batch
variable [Finite X] (B : Batch E A) {κ : ℝ}

omit [Finite X] in
theorem spacing_pos (hk : 0 < κ) : 0 < B.spacing κ :=
  div_pos (B.J.width_pos κ hk) B.log_pos

def energyBill (hk : 0 < κ) (i : Fin B.d) (σ : E →+* ℂ) :=
  letI := Fintype.ofFinite X
  let s := B.J.split σ hk (B.spacing_pos hk)
  𝔼 x : X, s.node.localCost
    (run (Endpoint.Split.embed s.V) (B.J.centered σ (B.signal i) x))

theorem energy_eq (hk : 0 < κ) (i : Fin B.d) (σ : E →+* ℂ) :
    B.energyBill hk i σ = B.varianceBill κ i σ := by
  let : Fintype X := Fintype.ofFinite X
  let s := B.J.split σ hk (B.spacing_pos hk)
  have he (x : X) := s.local_energy
    (B.J.coherent σ hk (B.spacing_pos hk) (B.signal i) x)
  calc
    _ = 𝔼 x : X, ∑ j, B.J.m κ j * ‖B.J.centered σ (B.signal i) x j‖^2 :=
      expect_congr rfl fun x _ => he x
    _ = _ := by
      simp_rw [expect_sum_comm,← Finset.mul_expect]
      rfl

def nodeBill (hk : 0 < κ) (i : Fin B.d) (σ : E →+* ℂ) :=
  let s := B.J.split σ hk (B.spacing_pos hk)
  (B.energyBill hk i σ + (s.Vᵀ * s.V).trace) / (2 * (B.Y+1)^2)

theorem nodeBill_le (hk : 0 < κ) (i : Fin B.d) (σ : E →+* ℂ) :
    B.nodeBill hk i σ ≤ (B.varianceBill κ i σ +
      2 * ∑ j, (B.J.lines σ hk).F (B.spacing κ) j) / (2*(B.Y+1)^2) := by
  dsimp only [nodeBill]
  rw [B.energy_eq,Endpoint.Split.trace]
  exact div_le_div_of_nonneg_right (add_le_add le_rfl
    ((B.J.classes σ hk).factors (B.spacing_pos hk)).2.1) (by positivity)

theorem node_cost (hk : 0 < κ) (hb : B.Admissible) :
    B.ω * (∑ i, 𝔼 σ,
      let s := B.J.split σ hk (B.spacing_pos hk)
      B.nodeBill hk i σ + B.J.price κ
        (fun j => s.L j j / (B.Y+1)) (fun j => (B.Y+1) * s.U j j)) ≤
      B.cost κ Erdos137.Up.loose := by
  simp only [Pieces.L_eq,Pieces.U_eq]
  exact B.price_cost hk hb (B.nodeBill hk) (B.nodeBill_le hk)

end Batch
end Erdos137.Relative.Joint
#print axioms Erdos137.Relative.Joint.Batch.energy_eq
#print axioms Erdos137.Relative.Joint.Batch.node_cost
