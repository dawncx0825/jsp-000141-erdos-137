import GeomLiveOrder
import GeomMovingLift
import GeomGridPhase

/- A live polynomial transition reduced in a scaled model. The
   input is the original local lift identity. No valuation, rank
   comparison or envelope inequality is required of its entries. -/
noncomputable section
namespace Erdos137.Relative.Cascade.Phase
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone ProbeCalculus Profile Filter Finset Sensor MvPolynomial Hermite
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} {X : L.ι → Type}
  [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
  {A : ∀ k, Env (X k)} {n : ℕ} {I : Type} [Fintype I]
  {B u a : ℝ} {α : Type} [Fintype α] {weight : α → ℝ}
  {j : I → Fin n} {z : I → Column (n+1) a u B}
  {ν : I → ℝ} {U V : Mat I} {coord : I → α} (o : Phase z j)
  (ord : Layer.Order ν U V) (hw : Layer.Order.Weights ν weight coord o.R)
  (hd : ∀ i, D (z i) ((j i).val+1) = weight (coord i))
  (he : o.φ = Node.potential ν o.R)

include hw hd in
omit [Fintype α] in
theorem target_pos (hr : 0 < o.R) (i k : I) : 0 < o.target i k := by
  have h : 0 < (Fintype.card I:ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  apply lt_max_of_lt_left
  rw [hd]
  refine sub_pos.mpr (lt_of_lt_of_le ?_ (hw.large i))
  exact lt_mul_of_one_lt_left hr (lt_add_of_pos_left _ h)

include hd he in
omit [NumberField K] in
theorem live_high (N : Node I) (Z : I → I → MvPolynomial α ℂ) (m : ℕ)
    (i k : I) {P : MvPolynomial α K}
    (hp : P.support ⊆ ((ord.tri hw).remainder N Z m i k).support) :
    High (shiftWeight weight o.R) (o.target i k) ((ord.tri hw).deform i k P) := by
  have h : (ord.tri hw).Potential o.φ o.R := he.symm ▸ ord.potential hw
  exact o.warped h hd N Z m i k hp

def live_edge (hd : ∀ i, D (z i) ((j i).val+1) = weight (coord i))
    (he : o.φ = Node.potential ν o.R) (hr : 0 < o.R) {R : Read L.series A} {cut : Cut}
    (x y w : I → Lift L X) (hx : Integral L x) (hy : Integral L y)
    (ok : typed A cut (residues L y))
    (localInput : layer A cut a (fun i => (z i).G (j i).val) (residues L y) ≤ R)
    (T : Chart L (shiftWeight weight o.R))
    (N : Node I) (Z : I → I → MvPolynomial α ℂ) (m : ℕ)
    (P : I → I → MvPolynomial α K)
    (hp : ∀ i k, (P i k).support ⊆ ((ord.tri hw).remainder N Z m i k).support)
    (hi : ∀ i k d, d ∈ ((ord.tri hw).deform i k (P i k)).support →
      v.abv (((ord.tri hw).deform i k (P i k)).coeff d) ≤ 1)
    (update : ∀ᶠ b in L.U, ∀ i t, w i b t = y i b t +
      ∑ k, eval₂Hom L.emb (T.x b.1) ((ord.tri hw).deform i k (P i k)) * x k b t) :
    Edge R cut a (fun i => (z i).F ((j i).val+1)) (fun i => (z i).G ((j i).val+1))
      (fun i => (z i).G (j i).val) (residues L x) (residues L w) :=
  o.of_lift x y w hx hy ok localInput T (fun i k => (ord.tri hw).deform i k (P i k))
    (fun i k => o.live_high ord hw hd he N Z m i k (hp i k))
    (o.target_pos hw hd hr) hi update

end Erdos137.Relative.Cascade.Phase
#print axioms Erdos137.Relative.Cascade.Phase.live_edge
