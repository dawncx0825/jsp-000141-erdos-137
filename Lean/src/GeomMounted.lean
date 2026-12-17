import GeomWeightedEdge

/- A single chart per signal. The image of each chart variable is
   literally an arena coordinate with the actual trial weight.
   In particular its name remains fixed as the zoom varies. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Gather
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite Cascade Filter Clock
open scoped Classical BigOperators Topology

variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) (U : Joint.Common E) {κ M T B u r₀ ε : ℝ} {n : ℕ} (m : Mark G)
  (C : ℝ) (ρ : Routing.Radii ((G.mux P).grid g n))

abbrev Act (D : Type) (n : ℕ) := Axes (pin G D m) n

def wt (κ T : ℝ) (a : Act G m D n) :=
  score G P g m C ρ κ T a.1 a.2.succ

def port (n b : ℕ) (a : Act G m D n) : (routing G P g n).ports b :=
  .inl ⟨a.1.val,cursor G P g m a.1 a.2.succ⟩

def view (κ T C u M : ℝ) (b : ℕ) (ρ : Routing.Radii ((G.mux P).grid g n)) :=
  shiftWeight ((routing G P g n).weights (adjust G P g C ρ) κ T C u b) (M/b)

theorem weight_at (κ T u M : ℝ) (b : ℕ) (a : Option (Act G m D n)) :
    view G P g κ T C u M b ρ (a.map (port G P g m n b)) =
      shiftWeight (wt G P g m C ρ κ T) M a / b := by
  cases a with
  | none => exact (neg_div ..).symm
  | some _ => rfl

def chart (κ T u M : ℝ) :
    Chart (U.Z.coldLab U.P.v₀) (shiftWeight (wt G P g m C ρ κ T) M) where
  x i a := U.S.arena.x (view G P g κ T C u M (U.Z.b i) ρ)
    (a.map (port G P g m n (U.Z.b i)))
  norm := .of_forall fun i a => by
    have hh := (U.S.generic_lab (U.Z.cold U.P.v₀ i)).av_x
      (view G P g κ T C u M (U.Z.b i) ρ) (a.map (port G P g m n (U.Z.b i)))
    rw [weight_at] at hh
    exact hh

def headVar (κ T u M : ℝ) (p : Selected (pin G D m) n) (i : U.Z.I) :=
  U.S.arena.x (view G P g κ T C u M (U.Z.b i) ρ)
    (some (.inl ⟨p.val,cursor G P g m p 0⟩))

theorem head_size (hM : 0 ≤ M)
    (h : (setup G P g U hM m ρ κ C).Ready ε u B r₀ T)
    (p : Selected (pin G D m) n) :
    ∀ᶠ i in (U.Z.coldLab U.P.v₀).u, ((U.Z.coldLab U.P.v₀).lab i).av
      (headVar G P g U m C ρ κ T u M p i) =
      Real.exp (-(Cascade.D (((setup G P g U hM m ρ κ C).build h).col p) 0 /
        (U.Z.coldLab U.P.v₀).b i)) := by
  refine .of_forall fun i => ?_
  have he := score_eq G P g U m C ρ hM h p 0
  rw [Fin.val_zero] at he
  rw [← he]
  exact (U.S.generic_lab (U.Z.cold U.P.v₀ i)).av_x
    (view G P g κ T C u M (U.Z.b i) ρ) (some (.inl ⟨p.val,cursor G P g m p 0⟩))

def Ordered (κ M T : ℝ) : Prop :=
  ∀ q : ℕ, Layer.Order.Weights (ν (pin G D m) (G.mux P) g)
    (wt G P g m C ρ κ T) (fun t : Live (pin G D m) n q => t.val) M

theorem inner (κ : ℝ) (hM : 0 ≤ M) (he : 0 < ε) :
    ∃ r₀ B : ℝ, 0 < r₀ ∧ 0 < B ∧ M ≤ B/2*r₀ ∧
      ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ᶠ T in atTop,
        (setup G P g U hM m ρ κ C).Ready ε u B r₀ T ∧ Ordered G P g m C ρ κ M T := by
  let S := setup G P g U hM m ρ κ C
  obtain ⟨r,B,hr,hB,hm,hu⟩ := S.inner he M
  refine ⟨r,B,hr,hB,hm,hu.mono ?_⟩
  intro u h
  filter_upwards [h,universal (pin G D m) (G.mux P) g n u B r M hM] with T ht hw
  unfold Ordered
  refine ⟨ht,hw (fun p => (Routing.schedule U ((G.mux P).grid g n) κ ρ).γ p.val)
    (fun p => (((S.build ht).b p).fit ((S.build ht).late p))) (wt G P g m C ρ κ T) ?_⟩
  intro p j
  exact score_eq G P g U m C ρ hM ht p j.succ

end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.chart
#print axioms Erdos137.Relative.Multiplex.Gather.head_size
#print axioms Erdos137.Relative.Multiplex.Gather.inner
