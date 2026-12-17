import ScalarFramePriorAssembly
import ScalarFramePriorOutputs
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
  {Q : Type} [Fintype Q] {x : Q → P → X → Vec K n} {H : Q → ℝ} {s : Finset Q}



variable {Y : Type} [Finite Y] [Nonempty Y] {B : Env Y} {y : Q → P → Y → Vec K n}
  (F : Fleet A x e H weight I d T J univ) (G : Fleet B y e H weight I d T J univ)
  (C : Q → Circuit K P n e weight I d T J)
  (z : W.Val (fun _ => F.work.Y)) (z' : W.Val (fun _ => G.work.Y))


def vector (z : F.work.Y) := fun q => F.out q z

theorem vector_typed : F.work.env.Typed J (vector F) :=
  fun _ _ h => funext fun q => F.typed q h

set_option maxHeartbeats 450000 in
theorem vector_at (p : P → 𝓞 K) (hF : Verified F C) (hG : Verified G C)
    (ht : ∀ q l i, A.Typed (I l i) (fun y => x q l y i))
    (ht' : ∀ q l i, B.Typed (I l i) (fun t => y q l t i))
    (hz : W.Sees (F.work.aux.read L) z) (hz' : W.Sees (G.work.aux.read L) z')
    (hh : ∀ q, 0 ≤ H q) (hu : ∀ q, h ≤ levelTop (H q) d)
    (hp : ∀ q, entered (q:=q) p x y (W:=W) (fun i w => F.work.proj (z i w))
      (fun i w => G.work.proj (z' i w)) weight T (H q)) :
    W.At (up h) (fun i w => vector G (z' i w) - (∏ l ∈ T, p l) • vector F (z i w)) := by
  refine World.at_pi.mpr fun q => ?_
  have hd := collect F G C z z' p hF hG ht ht' (by rw [Test.scale_one];exact hz)
    (by rw [Test.scale_one];exact hz') q (mem_univ q) (hh q) (hp q)
  exact hd.cool (by simpa using hu q)

end
end Erdos137.Scalar.Frame.Cold.Prior
