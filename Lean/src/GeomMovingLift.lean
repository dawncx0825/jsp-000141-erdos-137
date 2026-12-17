import GeomMovingScore
import GeomPotential
import GeomScoreLift

/- The moving profile estimate accepts the actual warped polynomial
   transfer. Reduction uses only positive-weight monomials and the
   original scaled-model rings. The two score inequalities hold even
   if the input and output row come from different sheets. -/
noncomputable section
namespace Erdos137.Relative.Cascade.Phase
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone ProbeCalculus Profile Filter Finset Sensor MvPolynomial Hermite
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} {X : L.ι → Type}
  [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
  {A : ∀ k, Env (X k)} {n : ℕ} {I : Type} [Fintype I]
  {B u a : ℝ} {α : Type} {weight : α → ℝ}
  {j : I → Fin n} {z : I → Column (n+1) a u B}

def target (o : Phase z j) (i k : I) : ℝ :=
  max (D (z i) ((j i).val+1) - o.R) (D (z k) ((j k).val+1) + (o.φ i - o.φ k))

def of_poly (o : Phase z j)
    {R : Read L.series A} {cut : Cut} {x w : I → signal L X}
    (y : I → signal L X) (ok : typed A cut y)
    (localInput : layer A cut a (fun i => (z i).G (j i).val) y ≤ R)
    (T : Chart L weight) (P : I → I → MvPolynomial α K)
    (h : ∀ i k, High weight (o.target i k) (P i k))
    (hp : ∀ i k, 0 < o.target i k)
    (hi : ∀ i k d, d ∈ (P i k).support → v.abv ((P i k).coeff d) ≤ 1)
    (update : ∀ i, ∀ᶠ b in L.U, ∀ t, w i b t = y i b t + ∑ k, T.coeff (P i k) b * x k b t) :
    Edge R cut a (fun i => (z i).F ((j i).val+1)) (fun i => (z i).G ((j i).val+1))
      (fun i => (z i).G (j i).val) x w := by
  choose s hs hv using fun i k d => T.poly_value (h i k) (hp i k) (hi i k) d
  exact {
    y := y
    ok := ok
    localInput := localInput
    J := fun i k => ↥(P i k).support
    m := fun i k d => T.reduced d.val ((P i k).coeff d.val)
    s := s
    val := hv
    score := fun i k d => o.score i k (hv i k d).nonneg
      (le_max_right _ _ |>.trans (hs i k d)) (le_max_left _ _ |>.trans (hs i k d))
    update := fun i => by simpa only [Chart.coeff,Finset.sum_mul] using update i
  }

def of_lift (o : Phase z j) {R : Read L.series A} {cut : Cut}
    (x y w : I → Lift L X) (hx : Integral L x) (hy : Integral L y)
    (ok : typed A cut (residues L y))
    (localInput : layer A cut a (fun i => (z i).G (j i).val) (residues L y) ≤ R)
    (T : Chart L weight) (P : I → I → MvPolynomial α K)
    (h : ∀ i k, High weight (o.target i k) (P i k))
    (hp : ∀ i k, 0 < o.target i k)
    (hi : ∀ i k d, d ∈ (P i k).support → v.abv ((P i k).coeff d) ≤ 1)
    (update : ∀ᶠ b in L.U, ∀ i t,
      w i b t = y i b t + ∑ k, eval₂Hom L.emb (T.x b.1) (P i k) * x k b t) :
    Edge R cut a (fun i => (z i).F ((j i).val+1)) (fun i => (z i).G ((j i).val+1))
      (fun i => (z i).G (j i).val) (residues L x) (residues L w) := by
  refine o.of_poly (residues L y) ok localInput T P h hp hi ?_
  intro i
  have he := eventually_all.mpr (fun k => T.reduce (h i k) (hp i k) (hi i k))
  filter_upwards [he,hx,hy,update] with b hb hx hy hu
  intro t
  let m (k : I) := eval₂Hom L.emb (T.x b.1) (P i k)
  have hm (k : I) (_ : k ∈ univ) : m k * x k b t ∈ (L.lab b.1).S b.2 :=
    mul_mem (hb k).1 (hx k t)
  unfold residues
  rw [hu i t,ScaledModel.red,(L.lab b.1).red_add (hy i t) (sum_mem hm)]
  congr 1
  refine (Chart.red_sum (L := L) b _ _ hm).trans ?_
  refine sum_congr rfl (fun k _ => ?_)
  exact ((L.lab b.1).red_mul (hb k).1 (hx k t)).trans
    (congrArg (· * L.red b (x k b t)) (hb k).2)

variable [Fintype α] {U V : Mat I} {t : Node.Tri weight U V}

omit [NumberField K] in
theorem warped (o : Phase z j) (p : t.Potential o.φ o.R)
    (hd : ∀ i, D (z i) ((j i).val+1) = t.D i)
    (N : Node I) (Z : I → I → MvPolynomial α ℂ) (m : ℕ)
    (i k : I) {P : MvPolynomial α K}
    (hp : P.support ⊆ (t.remainder N Z m i k).support) :
    High (shiftWeight weight o.R) (o.target i k) (t.deform i k P) := by
  rw [target,hd,hd]
  have ht := t.deform_high N Z m p.loss p.room i k hp
  have hu := p.deform_high N Z m i k hp
  intro d h
  apply max_le _ (hu _ h)
  refine le_trans ?_ (ht _ h)
  split
  · subst k; exact sub_le_self _ p.loss
  exact sub_le_sub (le_max_left ..) le_rfl

end Erdos137.Relative.Cascade.Phase
#print axioms Erdos137.Relative.Cascade.Phase.of_lift
#print axioms Erdos137.Relative.Cascade.Phase.warped
