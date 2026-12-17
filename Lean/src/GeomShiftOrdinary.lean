import GeomOrdinary

/- A constant depending on the coefficient parameters but independent
   of the assignment does not change the power leg. This permits
   centering even the ordinary sensors in a joint torus estimate. -/
noncomputable section
namespace Erdos137.Relative.Multiplex
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone Sensor WindowPrice ProbeCalculus Profile Asymptotic Filter Finset Hermite
open scoped Classical

theorem power_translate {L : PriceModel} {Y : Type} [Finite Y] [Nonempty Y]
    {f g : Y → L.K} (hf : ∀ y, L.av (f y) ≤ 1) (hg : ∀ y, L.av (g y) ≤ 1)
    (h : ∃ a, ∀ y, g y = f y + a) : Leg.power L g = Leg.power L f := by
  obtain ⟨a,h⟩ := h
  obtain ⟨y⟩ := ‹Nonempty Y›
  have ha : L.av a ≤ 1 := by
    rw [show a = g y + -f y by rw [h]; ring]
    exact (L.ultra ..).trans (max_le (hg _) (by simpa using hf y))
  have he : g = f + (fun _ => a) := funext h
  apply le_antisymm
  · apply (Leg.closed_power L f).power_le
    rw [he]
    exact Submodule.add_mem _ (Leg.mem_power hf) (Leg.const_mem _ a ha)
  · apply (Leg.closed_power L g).power_le
    have he' : f = g - (fun _ => a) := by rw [he,add_sub_cancel_right]
    rw [he']
    exact Submodule.sub_mem _ (Leg.mem_power hg) (Leg.const_mem _ a ha)

namespace Bracket
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Mux.Schedule P v κ} {T : ℝ}
  [Fintype J] [Fintype D] [Finite X] [Nonempty X] (R : S.Run T L)

theorem centered [L.WindowLaws] [Bose] [Profiles] {y : Signal R} (i : D)
    (hy : ∀ k x, (L.lab k).av (y i k x) ≤ 1)
    (h : ∀ᶠ k : L.ι in L.U, ∃ a, ∀ x, y i k.1 x = R.sensed i k.1 x + a) :
    Packet R y (fun _ : Unit => i) 0 := by
  obtain ⟨V,hV,hp⟩ := ordinary R (y := R.sensed) i (.of_forall (fun _ => rfl))
  refine ⟨V,hV.congr ?_,hp⟩
  filter_upwards [h] with k hk
  have he : Leg.power (L.series.lab k) (y i k.1) =
      Leg.power (L.series.lab k) (R.sensed i k.1) :=
    power_translate (R.sensed_integral i k.1) (hy k.1) hk
  simp only [Fintype.sum_unique,he]

end Bracket

namespace Routing
variable {E X J D : Type} [Field E] [NumberField E] [Finite X] [Nonempty X]
  [Fintype J] [Fintype D] {A : Env X} {N : ℕ} (U : Joint.Common E)
  {P : Mux E A J D N} (R : Routing P)
  {κ T : ℝ} {ρ : Radii P} {Q : ∀ b, R.Input b}

set_option maxHeartbeats 850000 in
theorem center_reading (h : ∀ b, Suitable R κ T ρ (Q b))
    (ho : (schedule U P κ ρ).OK T) (i : D)
    (he : ∀ᶠ b in atTop, ∃ a, ∀ x, (Q b).P i x = R.ordinary T b i x + a) :
    Bracket.Packet (run U R h ho) (output U R h ho) (fun _ : Unit => i) 0 := by
  have := Cone.costs
  have := bose
  have := profiles
  apply Bracket.centered
  · intro k x
    exact high_generic (U.S.generic_lab (U.Z.cold U.P.v₀ k))
      ((Q _).high i x) ((Q _).integral i x)
  have hl := U.Z.tendsto_b.eventually he
  filter_upwards [(U.Z.coldLab U.P.v₀).eventually_fst.mpr hl] with k hk
  obtain ⟨a,ha⟩ := hk
  refine ⟨U.S.arena.eval (Q (U.Z.b k.1)).w a,fun x => ?_⟩
  change U.S.arena.eval (Q (U.Z.b k.1)).w ((Q (U.Z.b k.1)).P i x) = _
  erw [ha x,map_add]
  simp only [ordinary,map_sum,map_mul,map_prod,Arena.eval_X,Arena.eval_C]
  rfl

end Routing
end Erdos137.Relative.Multiplex
#print axioms Erdos137.Relative.Multiplex.power_translate
#print axioms Erdos137.Relative.Multiplex.Routing.center_reading
