import PricePriorReduce
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open scoped Classical
noncomputable section
variable {E Y X : Type} [Field E] [NumberField E] [Finite Y] [Nonempty Y]
  [Finite X] [Nonempty X] {B : Env Y} {A : Env X} {v : FinPlace E} {κ : ℝ}
  {s d loss δ : ℝ} {T R : Test E B}
attribute [local instance] Erdos137.Relative.Joint.allProfiles

theorem WarmUB.reduced_pull [IsGalois ℚ E] (P : WindowPrice.System E) (hk : 0 < κ)
    (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hw : WarmUB v κ (T.scale s) (R.scale s) (s*d - loss))
    {f : X → Y} (hf : A.Local B f) (extra : Test E A)
    (hr : (R.pull hf + extra).Pure)
    (hc : P.C.cost (R.pull hf + extra) + d ≤ P.C.cost (T.pull hf + extra) + δ) :
    loss - s*δ ≤ P.C.cost (T.pull hf + extra) - (P.W v κ).cost (T.pull hf + extra) := by
  apply reduced_loss P hk hs hr hc
  rw [map_add,map_add,← Test.pull_scale,← Test.pull_scale]
  exact (hw.pull hf).supplement

theorem WarmUB.reduced_mixed [IsGalois ℚ E] (P : WindowPrice.System E) (hk : 0 < κ)
    (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hw : WarmUB v κ (T.scale s) (R.scale s) (s*d - loss))
    (extra : Test E B) (Z : Test E A) (rows : Test E (B.prod A))
    (hr : ((R + extra).pull Env.local_fst + Z.pull Env.local_snd + rows).Pure)
    (hc : P.C.cost ((R + extra).pull Env.local_fst + Z.pull Env.local_snd + rows) + d ≤
      P.C.cost ((T + extra).pull Env.local_fst + Z.pull Env.local_snd + rows) + δ) :
    loss - s*δ ≤ P.C.cost ((T + extra).pull Env.local_fst + Z.pull Env.local_snd + rows) -
      (P.W v κ).cost ((T + extra).pull Env.local_fst + Z.pull Env.local_snd + rows) := by
  simp only [map_add,add_assoc] at hc hr ⊢
  exact hw.reduced_pull P hk hs Env.local_fst _ hr hc
end
end Erdos137.Price
#print axioms Erdos137.Price.WarmUB.reduced_mixed
