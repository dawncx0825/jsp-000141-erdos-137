import PricePriorRows
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open scoped Classical
noncomputable section
variable {E X Z M N : Type} [Field E] [NumberField E] [Finite X] [Nonempty X]
  [Finite Z] [Nonempty Z] {B : Env Z} {A : Env X} {v : FinPlace E} {κ : ℝ}
  {J α β : Type} [Fintype J] [Fintype α] [Fintype β]
  {c : J → Cut} {x : J → X → β → 𝓞 E} {z : J → Z → β → 𝓞 E}
  (hx : ∀ i, A.Typed (c i).I (x i)) (hz : ∀ i, B.Typed (c i).I (z i))
  (C : α → β → 𝓞 E) (t : J → α → ℝ)
  {f : X → M} {g : Z → N} {I I' : Sector} {H : ℝ} {s d loss δ : ℝ}
attribute [local instance] Erdos137.Relative.Joint.allProfiles

omit [NumberField E] [Finite X] [Nonempty X] [Finite Z] [Nonempty Z] in
theorem pure_comap {V : Test E A} (h : V.Pure) {u : Z → X} (hu : B.Local A u) :
    (V.pull hu).Pure := by
  have hall (t : Test E A) (p : Win E B → Prop) :
      (t.pull hu).All p ↔ t.All (fun w => p (w.pull hu)) := by
    induction t using Test.induct2 <;> simp_all
  simpa [Test.Pure,hall] using h

set_option maxHeartbeats 1300000 in
theorem mixed_gain [IsGalois ℚ E] (P : WindowPrice.System E) (hk : 0 < κ)
    (hs : s ∈ Set.Icc (0:ℝ) 1)
    {T R : Test E A} (U : Test E B) (hr : R.Pure) (hu : U.Pure)
    (hc : P.C.cost R + d ≤ P.C.cost T + δ)
    (hw : WarmUB v κ (T.scale s) (R.scale s) (s*d-loss))
    (hf : A.Typed I f) (hg : B.Typed I' g) (hH : 0 ≤ H) (ht : ∀ i j, t i j ≤ H)
    (F : J → M → β → 𝓞 E) (G : J → N → β → 𝓞 E)
    (he : ∀ i, x i = F i ∘ f) (he' : ∀ i, z i = G i ∘ g) :
    let Y := mixed hx hz C t T U
    loss - s*(δ + (rawSize I f H + rawSize I' g H)) ≤ P.C.cost Y - (P.W v κ).cost Y := by
  intro Y
  let rows := ∑ i, rowsTest (addTyped (hx i) (hz i)) C (t i)
  let V := R.pull (Env.local_fst (B:=B)) + U.pull (Env.local_snd (A:=A))
  have htaps : rows.Taps := by simp [rows,rowsTest,Test.Taps]
  have hp : (V + rows).Pure := (Test.all_add ..).mpr
    ⟨(Test.all_add ..).mpr ⟨pure_comap hr _,pure_comap hu _⟩,htaps.pure⟩
  have hh : WarmUB P.v₀ 0 rows 0 (rawSize I f H + rawSize I' g H) :=
    prior_rows hx hz C t hf hg hH ht F G he he'
  have h₁ := P.C_transfer.cost_le_of_ub (hh.above V)
  rw [add_zero] at h₁
  have h₂ : P.C.cost V = P.C.cost R + P.C.cost U := P.C_transfer.cost_prod .. 
  have h₃ : P.C.cost T + P.C.cost U ≤ P.C.cost Y :=
    (P.C_transfer.cost_prod T U).symm.le.trans (P.C_transfer.cost_mono le_self_add)
  refine reduced_loss P hk hs hp (d:=d) ?_ ?_
  · linarith only [h₁,h₂,h₃,hc]
  simp only [Y,mixed,V,rows,map_add,← Test.pull_scale]
  exact ((hw.pull Env.local_fst).supplement).supplement
end
end Erdos137.Price
#print axioms Erdos137.Price.mixed_gain
