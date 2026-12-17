import GeomDeviceArm

/- A marked arm in the common routing. The offset remains free for
   restoring the centers at the final output. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Gather
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone Sensor WindowPrice WindowPrice.Mux Finset Clock MvPolynomial Hermite NumberField
open scoped Classical
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  {G : Joint.Plan E A} [Fintype D] [DecidableEq D] {P : Mux E A Unit D 1}
  {g : Factor} {n b : ℕ} {m : Mark G}
  {κ C M T u ε : ℝ} {hk : 0 < κ} {U : Joint.Common E}
  [Fintype X] {v : InfinitePlace E} (d : Dial G P g hk U C n M T u ε v m)

namespace MarkedDevice
variable {d} (Y : MarkedDevice d) (p : Selected (pin G D m) n)

theorem head_score (d : Dial G P g hk U C n M T u ε v m) (h : M ≤ T^2*d.r) :
    M ≤ score G P g m C (rad G P g hk C v n) κ T p 0 := by
  rw [score_eq G P g U m C _ d.positive.le d.ready,Fin.val_zero]
  let H := (setup G P g U d.positive.le m (rad G P g hk C v n) κ C).build d.ready
  exact h.trans
    (((H.b p).fit (H.late p)).head (H.start p) (H.base p))

end MarkedDevice
end Erdos137.Relative.Multiplex.Gather
noncomputable section
namespace Erdos137.Relative.Multiplex.Gather
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite Real NumberField Filter
open scoped Classical BigOperators Topology
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {n : ℕ} {κ C M δ ε T u : ℝ}
  (hk : 0 < κ) [Fintype X] [Nonempty X] (U : Joint.Common E)

omit [Nonempty X] in
theorem head_tuning (C : ℝ) (n : ℕ) (hM : 0 < M) (he : 0 < ε) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ᶠ T in atTop, ∃ d : Tuning G P g hk U C n M T u ε, ∀ v m, M ≤ T^2*(d v m).r := by
  have ht (v : InfinitePlace E) (m : Mark G) :
      ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ᶠ T in atTop, ∃ d : Dial G P g hk U C n M T u ε v m, M ≤ T^2*d.r := by
    obtain ⟨r,B,hr,hB,hm,h⟩ := inner G P g U m C (rad G P g hk C v n) κ hM.le he
    filter_upwards [h] with u hu
    filter_upwards [hu,eventually_ge_atTop (M/r),eventually_ge_atTop (1:ℝ)] with T hT hTr ht
    refine ⟨⟨hM,r,B,hr,hB,hm,hT.1,hT.2⟩,?_⟩
    exact (div_le_iff₀ hr).mp (hTr.trans (by nlinarith))
  filter_upwards [eventually_all.mpr fun v => eventually_all.mpr (ht v)] with u hu
  filter_upwards [eventually_all.mpr fun v => eventually_all.mpr (hu v)] with T hT
  exact ⟨fun v m => (hT v m).choose,fun v m => (hT v m).choose_spec⟩

end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.MarkedDevice.head_score
#print axioms Erdos137.Relative.Multiplex.Gather.head_tuning
