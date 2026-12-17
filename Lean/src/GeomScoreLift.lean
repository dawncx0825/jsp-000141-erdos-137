import GeomScorePath

/- Reduce the polynomial transition directly from the ambient field.
   This uses the original iterated ultrafilter. No extension of a
   reduction homomorphism to the full field is needed. -/
noncomputable section
namespace Erdos137.Relative.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone ProbeCalculus Profile Filter Finset Sensor MvPolynomial
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} {X : L.ι → Type}
  [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
  {A : ∀ k, Env (X k)} {n : ℕ} {I : Type} [Fintype I]
  {B u a : ℝ} {α : Type} {weight : α → ℝ}
  {j : ℕ} {z : I → Column n a u B}

abbrev Lift (L : ScaledModel v κ) (X : L.ι → Type) := ∀ b, X b → L.B

def residues (L : ScaledModel v κ) {X : L.ι → Type} (x : I → Lift L X) (i : I) : signal L X :=
  fun b t => L.red b (x i b t)

def Integral (L : ScaledModel v κ) {X : L.ι → Type} (x : I → Lift L X) : Prop :=
  ∀ᶠ b in L.U, ∀ i t, x i b t ∈ (L.lab b.1).S b.2

def Edge.of_lift (o : Order z j) {R : Read L.series A} {cut : Cut}
    (x y w : I → Lift L X) (hx : Integral L x) (hy : Integral L y)
    (ok : typed A cut (residues L y))
    (localInput : layer A cut a (fun i => (z i).G j) (residues L y) ≤ R)
    (T : Chart L weight) (P : I → I → MvPolynomial α K)
    (h : ∀ i k, High weight (o.threshold i k) (P i k))
    (hp : ∀ i k, 0 < o.threshold i k)
    (hi : ∀ i k d, d ∈ (P i k).support → v.abv ((P i k).coeff d) ≤ 1)
    (update : ∀ᶠ b in L.U, ∀ i t,
      w i b t = y i b t + ∑ k, eval₂Hom L.emb (T.x b.1) (P i k) * x k b t) :
    Edge R cut a (fun i => (z i).F (j+1)) (fun i => (z i).G (j+1))
      (fun i => (z i).G j) (residues L x) (residues L w) := by
  refine Edge.of_poly o (residues L y) ok localInput T P h hp hi ?_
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

end Erdos137.Relative.Cascade
#print axioms Erdos137.Relative.Cascade.Edge.of_lift
