import ScalarFramePriorVerified

namespace Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice SectorTap Cone NumberField Finset Filter Jets
open scoped Classical BigOperators
noncomputable section
variable {K X P S : Type} [Field K] [NumberField K]
  {n : ℕ} {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
  {e h : ℝ} {weight : P → ℝ} {I : P → Fin n → Sector}
  {d : ℕ} {T U : Finset P} {J : Sector}

variable [Finite X] [Nonempty X] {A : Env X} 
  {Q : Type} {x : Q → P → X → Vec K n} {H : Q → ℝ} {s : Finset Q}



variable {Y : Type} [Finite Y] [Nonempty Y] {B : Env Y} {y : Q → P → Y → Vec K n}
  (F : Fleet A x e H weight I d T J s) (G : Fleet B y e H weight I d T J s)
  (C : Q → Circuit K P n e weight I d T J)
  (z : W.Val (fun _ => F.work.Y)) (z' : W.Val (fun _ => G.work.Y))

def entered (p : P → 𝓞 K) {q : Q}
    (x : Q → P → X → Vec K n) (y : Q → P → Y → Vec K n)
    (z : W.Val (fun _ => X)) (z' : W.Val (fun _ => Y))
    (weight : P → ℝ) (T : Finset P) (h : ℝ) :=
  ∀ l ∈ T, ∀ k, weight l = 1/(2:ℝ)^k →
    W.At (up (levelTop h k)) (fun i w r => y q l (z' i w) r - p l*x q l (z i w) r)

set_option maxHeartbeats 600000 in
theorem collect (p : P → 𝓞 K) (hF : Verified F C) (hG : Verified G C)
    (ht : ∀ q l i, A.Typed (I l i) (fun y => x q l y i))
    (ht' : ∀ q l i, B.Typed (I l i) (fun t => y q l t i))
    (hz : W.Sees ((F.work.aux.scale 1).read L) z) (hz' : W.Sees ((G.work.aux.scale 1).read L) z')
    (q : Q) (hq : q ∈ s) (hh : 0 ≤ H q)
    (hp : entered (q:=q) p x y (W:=W) (fun i w => F.work.proj (z i w))
      (fun i w => G.work.proj (z' i w)) weight T (H q)) :
    W.At (up (levelTop (H q) d)) (fun i w r => G.out q (z' i w) r -
      (∏ l ∈ T, p l)*F.out q (z i w) r) := by
  have he := hF L W z hz q hq
  have he' := hG L W z' hz' q hq
  refine World.at_pi.mpr fun r => (Term.move hh p he he' ?_ r).diff
  intro l hl k hw i
  exact ⟨hz.assigns.typed (.of_forall fun _ => (ht q l i).comp F.work.loc),
    hz'.assigns.typed (.of_forall fun _ => (ht' q l i).comp G.work.loc),
    hz.assigns.zero.map (fun _ t => x q l (F.work.proj t) i),
    hz'.assigns.zero.map (fun _ t => y q l (G.work.proj t) i),
    (hp l hl k hw).map (fun _ a => a i)⟩

theorem descend {v w : Data W K n} {α : 𝓞 K}
    (h₀ : W.At (up e) (fun i t r => w i t r - α*v i t r))
    (he : h ≤ e) :
    W.At (up h) (fun i t r => w i t r - α*v i t r) :=
  h₀.cool (by simpa using he)

end
end Erdos137.Scalar.Frame.Cold.Prior
