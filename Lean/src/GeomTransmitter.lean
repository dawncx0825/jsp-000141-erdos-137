import GeomMarkedInput

/- The certificate for a matrix of polynomials can be prepared
   before choosing a lab. Crossing two different partitions of the
   live rows only uses the strict frequency support of each side. -/
noncomputable section
namespace Erdos137.Relative.Hermite.Layer
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor ProbeCalculus Profile Filter Finset Cascade MvPolynomial
open scoped Classical

variable {E I α : Type} [Field E] [NumberField E] [Fintype I] [Fintype α]
    {ν : I → ℝ} {w : α → ℝ} {coord : I → α} {M : ℝ}
    {v : FinPlace E} {P : I → I → MvPolynomial (Option α) E}

/-- Common support and coefficient conditions for linear transmission.
    The order and the approximation degree can vary with the slice. -/
structure Transfer (v : FinPlace E) (hw : Order.Weights ν w coord M)
    (P : I → I → MvPolynomial (Option α) E) : Prop where
  coeff : ∀ i k d, d ∈ (P i k).support → v.abv ((P i k).coeff d) ≤ 1
  produced : ∃ (U V : Mat I) (h : Order ν U V) (N : Node I)
      (Z : I → I → MvPolynomial α ℂ) (m : ℕ) (Q : I → I → MvPolynomial α E),
    (∀ i k, (Q i k).support ⊆ ((h.tri hw).remainder N Z m i k).support) ∧
    ∀ i k, P i k = (h.tri hw).deform i k (Q i k)

namespace Transfer
variable {κ : ℝ} {L : ScaledModel v κ} {X : L.ι → Type}
  [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
  {A : ∀ k, Env (X k)} {n : ℕ} {B u a : ℝ}
  {j : I → Fin n} {z : I → Column (n+1) a u B}
  {hw : Order.Weights ν w coord M}

section
variable
  (h : Transfer v hw P) (T : Chart L (shiftWeight w M))

variable (o : Phase z j) (hd : ∀ i, D (z i) ((j i).val+1) = w (coord i))
  (he : o.φ = Node.potential ν M) (hr : o.R = M)

include h in
theorem positive (hm : 0 < M) (i k : I) :
    ∃ s : ℝ, 0 < s ∧ High (shiftWeight w M) s (P i k) := by
  obtain ⟨U,V,t,N,Z,m,Q,hQ,eq⟩ := h.produced
  rw [eq]
  let R := t.tri hw
  have H : M < R.D i := by
    have hc : 0 < (Fintype.card I:ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
    exact lt_of_lt_of_le (lt_mul_of_one_lt_left hm (lt_add_of_pos_left _ hc)) (hw.large i)
  refine ⟨_,?_,R.deform_high N Z m hm.le (Node.allow M hm.le) i k (hQ i k)⟩
  split
  · subst k; exact hm.trans H
  exact sub_pos.mpr (H.trans_le (le_max_left ..))

include h in
theorem integral (hm : 0 < M) :
    ∀ᶠ (b : L.ι) in L.U, ∀ i k, eval₂Hom L.emb (T.x b.1) (P i k) ∈ (L.lab b.1).S b.2 := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
  obtain ⟨s,hs,hp⟩ := h.positive hm i k
  exact (T.reduce hp hs (h.coeff i k)).mono fun _ h => h.1

include h hd he hr in
theorem score (i k : I) : High (shiftWeight w M) (o.target i k) (P i k) := by
  subst M
  obtain ⟨U,V,t,N,Z,m,Q,hQ,eq⟩ := h.produced
  rw [eq]
  exact o.live_high t hw hd he N Z m i k (hQ i k)

end

def edge (h : Transfer v hw P) (T : Chart L (shiftWeight w M))
    (o : Phase z j) (hd : ∀ i, D (z i) ((j i).val+1) = w (coord i))
    (he : o.φ = Node.potential ν M) (hr : o.R = M)
    (hm : 0 < M) {R : Read L.series A} {cut : Cut}
    (x y r : I → Lift L X) (hx : Integral L x) (hy : Integral L y)
    (ok : typed A cut (residues L y))
    (localInput : layer A cut a (fun i => (z i).G (j i).val) (residues L y) ≤ R)
    (update : ∀ᶠ (b : L.ι) in L.U, ∀ i t, r i b t = y i b t +
      ∑ k, eval₂Hom L.emb (T.x b.1) (P i k) * x k b t) :
    Edge R cut a (fun i => (z i).F ((j i).val+1)) (fun i => (z i).G ((j i).val+1))
      (fun i => (z i).G (j i).val) (residues L x) (residues L r) := by
  subst M
  exact o.of_lift x y r hx hy ok localInput T P (h.score o hd he rfl)
    (o.target_pos hw hd hm) h.coeff update

end Transfer
end Erdos137.Relative.Hermite.Layer
#print axioms Erdos137.Relative.Hermite.Layer.Transfer.integral
#print axioms Erdos137.Relative.Hermite.Layer.Transfer.edge
