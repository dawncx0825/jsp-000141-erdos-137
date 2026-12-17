import GeomDevicePath

/- A selected path has one full sector, denominator one, and an
   additional empty position. The first coordinate is split off. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Gather
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone Sensor WindowPrice WindowPrice.Mux Finset Clock MvPolynomial
open scoped Classical
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {n : ℕ} (m : Mark G) (p : Selected (pin G D m) n)

theorem pre_product {R : Type} [CommMonoid R] (f : Fin (n+3) → R) (j : Fin (n+2)) :
    ∏ k ∈ Iic j.succ, f k = f 0 * ∏ i ∈ Iic j, f i.succ := by
  have he : Iic j.succ = insert 0 ((Iic j).image Fin.succ) := by
    ext k
    cases k using Fin.cases <;> simp
  rw [he,prod_insert (by simp),prod_image (Fin.succ_injective _).injOn]

theorem single (a : ((G.mux P).grid g n).Piece p.val) :
    a = ((G.mux P).grid g n).core p.val := by
  have hc := same_cut G P g m p
  have hj : (((G.mux P).grid g n).win p.val).cut.J =
      (((G.mux P).grid g n).win p.val).cut.I := by rw [hc]; rfl
  rcases a with ⟨a,ha⟩
  rw [Cut.parts_self _ hj,mem_singleton] at ha
  exact Subtype.ext (ha.trans hj.symm)

theorem denominator : (((G.mux P).grid g n).win p.val).d = 1 := by
  rcases p with ⟨⟨i,x⟩,k,hk⟩
  change pin G D m k = i at hk
  subst i
  rfl

theorem datum_eq (b : ℕ) (x : ((G.mux P).grid g n).Assign b) (j : Fin (n+2)) :
    (∑ a : Option (((G.mux P).grid g n).Piece p.val),
      ((G.mux P).grid g n).coefficient (algebraMap E (AlgebraicClosure E)) true b p.val (j,a) x) =
      Device.datum (G.mux P) g (algebraMap E (AlgebraicClosure E)) x p j := by
  rw [Fintype.sum_option,sum_eq_single (((G.mux P).grid g n).core p.val)]
  · cases j using Fin.lastCases <;>
      simp [Device.datum,Device.letterAt,Device.lastValue,coefficient,carrier,denominator G P g m p]
  · exact fun a _ h => False.elim (h (single G P g m p a))
  simp

theorem spine (b : ℕ) (t : ((G.mux P).grid g n).Term p.val) :
    (∏ i ∈ (routing G P g n).path p.val ((routing G P g n).slot p.val t),
      MvPolynomial.X (Sum.inl ⟨p.val,i⟩ : (routing G P g n).ports b) :
      MvPolynomial _ (AlgebraicClosure E)) =
      MvPolynomial.X (.inl ⟨p.val,cursor G P g m p 0⟩) *
        ∏ j ∈ Iic t.1, MvPolynomial.X (port G P g m n b (p,j)) := by
  rcases p with ⟨⟨i,x⟩,k,hk⟩
  change pin G D m k = i at hk
  subst i
  let p := (⟨⟨pin G D m k,x⟩,k,rfl⟩ : Selected (pin G D m) n)
  exact pre_product (fun i => MvPolynomial.X
    (.inl ⟨p.val,cursor G P g m p i⟩ : (routing G P g n).ports b) :
      Fin (n+3) → MvPolynomial _ (AlgebraicClosure E)) t.1

end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.spine
#print axioms Erdos137.Relative.Multiplex.Gather.datum_eq
