import GeomDeviceRing

/- Induction on the actual transfer polynomial, with the two
   arithmetic requirements kept separate from its complex norm. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Clock.Device
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone Sensor WindowPrice WindowPrice.Mux Finset Cascade MvPolynomial Hermite Newton
open scoped Classical
variable {K X D I F : Type} [Field K] [NumberField K] [Field F] [CharZero F] [IsAlgClosed F]
  [Fintype D] [DecidableEq D] {A : Env X} {n q : ℕ}
  {c : I ↪ D} (B : Device K c n) (P : Mux K A Unit D 1) (g : Factor)
  (e : K →+* F) {l : ℝ} (x : (P.grid g n).Assign l)

structure Safe : Prop where
  main : ∀ q p k, B.wire q p k ∈ intPoly _ _
  aux : ∀ q p t, B.side q p t ∈ intPoly _ _
  reset : ∀ q p t, specialize (B.side q p t) = 0

omit [NumberField K] in
theorem early (p : Live c n q) : q < last D n + 2 := by
  have := final_time c p.val.1
  have := p.property
  omega

omit [NumberField K] in
theorem base_int (p : Live c n q) : IsIntegral ℤ (base P g e x p) := by
  unfold base
  cases p.val.2 using Fin.cases with
  | zero => exact isIntegral_zero
  | succ j =>
    simp only [Fin.cases_succ,letterAt]
    exact IsIntegral.add ((((P.grid g n).win _).x _).property.map e.toIntAlgHom)
      (Seed.value_integral F _)

omit [NumberField K] in
theorem local_int (t : Socket c n q × Bool) : IsIntegral ℤ (B.localValue P g e x t) := by
  unfold localValue
  dsimp only
  exact IsIntegral.add (((((P.grid g n).win _).x _).property.map
      (B.twist t.2).toIntAlgHom).map e.toIntAlgHom) (signSeed_int _ F _)

omit [NumberField K] in
theorem node_int (h : B.Safe) (p : Selected c n) (j : ℕ) :
    B.node P g e x p j ∈ intPoly _ _ := by
  have ht (p : Selected c n) : IsIntegral ℤ (lastValue P g x p : F) :=
    Seed.value_integral F _
  suffices f : ∀ d p j, B.walk P g e x d p j ∈ intPoly _ _ from f _ p j
  intro d
  induction d with
  | zero => exact fun p _ => intPoly_C (ht p)
  | succ d ih =>
    intro p j
    rw [walk]
    split
    · refine add_mem ?_ (sum_mem fun k _ =>
        mul_mem (integral_map (h.main _ _ k) e) (ih _ _))
      exact add_mem (intPoly_C (base_int P g e x _)) (sum_mem fun t _ =>
        mul_mem (integral_map (h.aux _ _ t) e) (intPoly_C (B.local_int P g e x t)))
    exact intPoly_C (ht p)

variable {v : FinPlace K} {M : ℝ} {w : Axes c n → ℝ}
  {hw : ∀ q, Layer.Order.Weights (ν c P g) w (fun p : Live c n q => p.val) M}

set_option maxHeartbeats 750000 in
theorem node_high (hM : 0 < M) (h : B.Valid P g v w M hw) (p : Selected c n) (j : ℕ) :
    High (shiftWeight w M) 0 (B.node P g e x p j) := by
  have ha (q : ℕ) (p : Live c n q) : High (shiftWeight w M) 0 (B.emit P g e x p) := by
    refine (High.const _).add (High.sum fun t _ => ?_)
    have hp : M ≤ w p.val := (Node.allow M hM.le).trans ((hw q).large p)
    exact (((h.side q (early p) p t).2.weaken (sub_nonneg.mpr hp)).embed e).right _
  suffices f : ∀ d p j, High (shiftWeight w M) 0 (B.walk P g e x d p j) from f _ p j
  intro d
  induction d with
  | zero => exact fun _ _ => High.const _
  | succ d ih =>
    intro p j
    rw [walk]
    split
    · rename_i hj
      let t : Live c n (beginAt c p+j) := ⟨(p,⟨j,hj⟩),rfl⟩
      refine (ha _ t).add (High.sum fun k _ => ?_)
      obtain ⟨s,hs,hp⟩ := (h.main _ (early t)).positive hM t k
      exact (((hp.embed e).mul (ih _ _)).weaken (by simpa using hs.le))
    exact High.const _

theorem reset_wire (h : B.Valid P g v w M hw) (p k : Live c n q) :
    specialize (B.wire q p k) = if p = k then MvPolynomial.X k.val else 0 := by
  obtain ⟨U,V,t,N,Z,m,Q,_,eq⟩ := (h.main _ (early p)).produced
  rw [eq,Node.Tri.specialize_deform]
  by_cases e : p = k <;> simp [e,Layer.Order.tri]

omit [NumberField K] in
theorem reset_emit (h : B.Safe) (p : Live c n q) :
    specialize (B.emit P g e x p) = C (base P g e x p) := by
  simp only [emit,map_add,map_sum,map_mul,specialize_map,h.reset,map_zero,zero_mul,
    sum_const_zero,add_zero]
  exact MvPolynomial.eval₂Hom_C _ _ _

theorem reset_step (h : B.Safe) (hv : B.Valid P g v w M hw) (p : Live c n q) :
    specialize (B.node P g e x p.val.1 p.val.2.val) =
      C (base P g e x p) + MvPolynomial.X p.val *
        specialize (B.node P g e x p.val.1 (p.val.2.val+1)) := by
  rw [B.advance P g e x p,map_add,B.reset_emit P g e x h p,map_sum]
  simp_rw [map_mul,specialize_map,B.reset_wire P g hv]
  rw [sum_eq_single p]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  simp

end Erdos137.Relative.Multiplex.Clock.Device
#print axioms Erdos137.Relative.Multiplex.Clock.Device.node_int
#print axioms Erdos137.Relative.Multiplex.Clock.Device.node_high
#print axioms Erdos137.Relative.Multiplex.Clock.Device.reset_step
