import PricePriorLift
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
  {f : X → M} {g : Z → N} {I I' : Sector} {H : ℝ}

def rawSize (I : Sector) (f : X → M) (H : ℝ) :=
  I.mass * H * log (Set.range f).ncard

omit [Finite Z] [Nonempty Z] in
theorem literal_ub (L : ScaledModel v κ) (hf : A.Typed I f) (hH : 0 ≤ H) :
    (Read.tap (up H) (fun _ => f) : Read L.series (fun _ => A)).UB ⊥
      (Asymptotic.const L.U (rawSize I f H)) := by
  simpa only [Read.tap_zero,temp_up,temp_zero,sub_zero,max_eq_left hH,Sector.width_const,
    Asymptotic.mk_const,rawSize] using
    Read.tap_ub (A:=fun _ => A) (L:=L.series) (up H) 0 (.of_forall fun _ => hf)

set_option maxHeartbeats 1200000 in
theorem prior_rows (hf : A.Typed I f) (hg : B.Typed I' g) (hH : 0 ≤ H)
    (ht : ∀ i j, t i j ≤ H)
    (F : J → M → β → 𝓞 E) (G : J → N → β → 𝓞 E)
    (he : ∀ i, x i = F i ∘ f) (he' : ∀ i, z i = G i ∘ g) :
    WarmUB v κ (∑ i, rowsTest (addTyped (hx i) (hz i)) C (t i)) 0
      (rawSize I f H + rawSize I' g H) := by
  intro L
  have h₁ := (literal_ub L hf hH).comap (.of_forall fun _ => Env.local_fst (B:=B))
  have h₂ := (literal_ub L hg hH).comap (.of_forall fun _ => Env.local_snd (A:=A))
  have hh := h₁.sup h₂
  rw [Read.comap_bot (.of_forall fun _ => Env.local_fst),
      Read.comap_bot (.of_forall fun _ => Env.local_snd),sup_bot_eq] at hh
  rw [map_add,Test.read_zero,Test.read_sum]
  refine hh.mono (Finset.sup_le fun i _ => Read.le_iff.mpr fun W y hy => ?_) le_rfl
  have ha := hy.assigns
  obtain ⟨hf',hg'⟩ := World.sees_sup.mp hy
  have hF := (World.sees_tap.mp ((World.sees_comap (.of_forall fun _ => Env.local_fst)).mp hf').2).2
  have hG := (World.sees_tap.mp ((World.sees_comap (.of_forall fun _ => Env.local_snd)).mp hg').2).2
  refine (rows_seen _ _ _ ha).mpr fun j => ?_
  let r := fun a : β → 𝓞 E => ∑ k, C j k * a k
  have hr := ha.typed (.of_forall fun _ => (addTyped (hx i) (hz i)).post r)
  have hr' := ha.zero.map (fun _ a => r (x i a.1 + z i a.2))
  refine (World.hasTapMod_of_at (c:=c i) (m:=0) (a:=up H) hr hr' ?_ (by simp)).mono (ht i j)
  rw [he i,he' i]
  exact (hF.pair hG).map (fun _ a => r (F i a.1 + G i a.2))
end
end Erdos137.Price
#print axioms Erdos137.Price.prior_rows
