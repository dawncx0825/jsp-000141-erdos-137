import PriceDepthStrip
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset Matrix
open scoped Classical
noncomputable section
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]


set_option maxHeartbeats 1200000 in
theorem deck_saturated
  (s : β → Jets.Slot p K) (d : β → α → ℕ)
  (R : β → Matrix α α P.R) (M : Matrix α α P.R) (hs : Function.Injective s) (h : DepthBook P s d R M) :
    ∃ lag : ℝ, 0 ≤ lag ∧ ∀ {ι : Type} {u : Ultrafilter ι} {L : Series u} {b : Budget p}
      (T : Frame L P b) (I : Sector) (g : Strip b),
      (∀ t, (s t).1 ≤ b.shifts) → (∀ t i, 2*d t i ≤ b.n) →
      Saturated T I (deck T I s d R g) M (g.tilt lag) := by
  by_cases hh : ∀ t i, d t i = 0
  · have hm : M.det = 1 := by simp [h.det,depthProd,hh]
    exact ⟨0,le_rfl,fun _ _ _ _ _ => Saturated.unit hm⟩
  push Not at hh
  obtain ⟨t,i,hi⟩ := hh
  have hi' := Nat.pos_of_ne_zero hi
  obtain ⟨k,U,N,S,hu,hk,he,hm,ht,hl,hN⟩ := depth_step P s d hs h t i hi'
  obtain ⟨l,h₁,h₂⟩ := deck_saturated s (dropDepth d t i) S N hs hN
  let c := P.w (s t) (R t i k)
  have hc : 0 ≤ c := P.w_nonneg ..
  refine ⟨c+l,add_nonneg hc h₁,?_⟩
  intro ι u L b T I g hb hj
  let f := g.tilt c
  have h₃ := deck_pivot T I s d R t i k U hi' (hj t i) (hb t) hu hk he g
  have h₄ := h₂ T I f hb (fun l j => (Nat.mul_le_mul_left _ (dropDepth_le d t i l j)).trans (hj l j))
  have h₅ := deck_step T I s d R t i (U * cutAxis P (s t) k) S hi'
    (by have := hj t i;omega) ht hl f
  rw [hm,← tilt_chain g hc h₁]
  refine Saturated.comp h₃ (deck_mono T I s d R (g.tilt_le c)) (deck_le T I s d R f)
    (f.tilt_le l) ?_
  rwa [h₅]
termination_by depthSum d
decreasing_by
  have := (depth_remove P s d t i hi').1
  omega

end
end Erdos137.Price
#print axioms Erdos137.Price.deck_saturated
