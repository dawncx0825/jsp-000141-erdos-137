import GeomMatrixRig

/-! The single-site local map in S §A4(ii). All deformed output
coordinates may be arbitrary integral polynomials in the perturbed
signals. In particular the polynomial degree need not be truncated.
This is a sufficient local condition on a coupled array. -/
namespace Erdos137.Relative.Newton
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Gauss Cone Finset NumberField Real Filter Topology
open scoped Classical BigOperators
noncomputable section

variable {ν A B X I : Type} [Field A] [Field B] {T : Trial A ν X}

theorem eval_mem {L : PriceModel} {M : Leg L X} (hc : M.Closed)
    (f : I → X → L.K) (hf : ∀ j, f j ∈ M.space)
    (P : MvPolynomial I L.int) :
    (fun x => MvPolynomial.eval₂Hom L.int.subtype (fun j => f j x) P) ∈ M.space := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using M.const_mem a.val a.property
  | add u v hu hv =>
    simp only [map_add]
    exact M.space.add_mem hu hv
  | mul_X u j h =>
    simp only [map_mul,MvPolynomial.eval₂Hom_X']
    exact hc.mul_mem h (hf j)

theorem site_sim {L : PriceModel} (M : Leg L X) (u : Fam L.K X) (H : Plane)
    (hs : ∀ x y, u.lay.rel H x y → x = y)
    (hu : ∀ k, (fun x => u.coeff x k) ∈ M.space) :
    (M.atSite H).out.Sim L.int u := by
  obtain ⟨_,_,h⟩ := M.exists_gen
  refine ((M.atSite H).out_gen.sim (h.atSite H).mem).trans ((h.sim H hu).trans ?_)
  exact Fam.sim_pull id (fun _ x y h' e => hs x y (e ▸ h')) (fun _ _ => rfl)

set_option maxHeartbeats 1000000 in
theorem Coupled.polynomial_sim [Finite ν] [Finite X] [Fintype I]
    (D : Coupled T) (a : Arena A B) (p : PriceAt B) (w₁ : Option ν → ℝ)
    (H : Plane) (hs : ∀ j, T.site j = H)
    (f : I → X → B) (hf : ∀ j x, p.av (f j x) ≤ 1)
    (P : T.gears.idx → MvPolynomial I p.lab.int)
    (he : ∀ x k, a.eval w₁ (D.array x k) =
      MvPolynomial.eval₂Hom p.lab.int.subtype (fun j => f j x) (P k)) :
    ((∑ j, Leg.power p.lab (f j)).atSite H).out.Sim p.lab.int
      (D.gears.mapCoeff (a.eval w₁)) := by
  apply site_sim
  · intro x y h
    exact funext fun j => h j (hs j).symm
  · intro k
    change (fun x => a.eval w₁ (D.array x k)) ∈ _
    simp_rw [he]
    refine eval_mem (L:=p.lab) (M:=∑ j, Leg.power p.lab (f j))
      (Leg.Closed.sum fun j _ => Leg.closed_power _ _) f ?_ (P k)
    intro j
    have hl : Leg.power p.lab (f j) ≤ ∑ k, Leg.power p.lab (f k) :=
      single_le_sum (f:=fun k => Leg.power p.lab (f k)) (fun _ _ => Leg.nonneg _) (mem_univ j)
    exact hl (Leg.mem_power (L:=p.lab) (hf j))

end
end Erdos137.Relative.Newton
#print axioms Erdos137.Relative.Newton.Coupled.polynomial_sim
