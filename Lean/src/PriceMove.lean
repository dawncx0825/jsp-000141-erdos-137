import PricePorts

namespace Erdos137.Scalar.Frame.Stage
open Module NumberField Finset Matrix Sink Setting Chain
open scoped Classical
noncomputable section
variable {E S C X : Type} [Field E] [NumberField E] {N m d : ℕ}
    {T D : ℕ → Request S C X}
    {B : Meter E (2*N)} {hb : ∀ v, (B v).det ≠ 0}
    {A : Chain E (Space E N) (S × ℕ)}
    (P : Stage A T D B hb m d) (l : ℕ) (s : S) (a : Piece E (2*N)) (h : ℕ)

open Erdos137.Price

def mainImage (i : Fin m) := P.act l (Pi.single i 1)

def stageGrid : Matrix (ActiveAux T m s h) (Live a.q h ⊕ ActiveAux D m s h) E :=
  Matrix.of fun i => Sum.elim
    (fun j => (Frame.change a.R a.det).symm (P.mainImage l i.val).1 j.val)
    (fun j => (P.mainImage l i.val).2 j.val)

theorem probes_unit (i : Fin m) (a : Piece E (2*N)) (j : Port (P.exitList l s a)) :
    P.probes l s a i j = P.project l s a (Pi.single i 1) j := by
  have he : (Pi.single i 1 ᵥ* P.probes l s a) = P.project l s a (Pi.single i 1) := by
    rw [probes,vecMul_transpose,LinearMap.toMatrix'_mulVec]
  rw [single_one_vecMul] at he
  exact congrFun he j

theorem stage_vol (cov : ∀ j : ActiveAux D m s h, ∃ b i, P.lane b i = j.val)
    (g : P.Move l s h a) :
    Vol (P.stageGrid l s a h) (g.factor^2) := by
  obtain ⟨e,he,ht⟩ := P.indexed_ports l s a h cov
  have hh := (Vol.at_cut g.exact_row).reindex (Equiv.refl _) e
  have eq : P.stageGrid l s a h =
      ((P.probes l s a).submatrix (fun i : ActiveAux T m s h => i.val)
       (fun j : Live (portOrder (P.exitList l s a)) h => j.val)).submatrix (Equiv.refl _) e := by
    ext i j
    simp only [submatrix_apply,Equiv.refl_apply,probes_unit]
    cases j with
    | inl j => rw [he,P.projected_main];rfl
    | inr j =>
      obtain ⟨b,k,hb,hk⟩ := ht j
      rw [hk,P.projected_lane,hb];rfl
  rw [eq]
  exact hh

end
end Erdos137.Scalar.Frame.Stage
#print axioms Erdos137.Scalar.Frame.Stage.stage_vol
