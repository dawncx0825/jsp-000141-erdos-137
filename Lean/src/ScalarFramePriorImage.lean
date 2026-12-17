import ScalarFramePriorGate

namespace Erdos137.Scalar.Frame.Cold.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Shadow
open scoped Classical BigOperators
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
  {K : Type} [Field K] [NumberField K] {t : ℝ}


variable {M R : Type} [AddCommGroup M] [Module (𝓞 K) M]
  [AddCommGroup R] [Module (𝓞 K) R] {α : 𝓞 K} {x y : W.Val (fun _ => M)}

omit [NumberField K] in
theorem image (g : M →ₗ[𝓞 K] R)
    (hi : Function.Injective (fun a : R => α • a))
    (hd : W.At (up t) (fun i w => y i w - α • x i w))
    (hy : W.At (up t) (fun i w => g (y i w))) :
    W.At (up t) (fun i w => g (x i w)) := by
  have ht : W.At (up t) (fun i w => α • g (x i w)) := by
    exact (hy.sub (hd.map (fun _ => g))).congr
      (.of_forall fun i => funext fun w => by simp)
  exact ht.of_factors (.of_forall fun i v w => fun h => hi h)

omit [NumberField K] in
theorem image_at {h : ℝ} (g : M →ₗ[𝓞 K] R)
    (hi : Function.Injective (fun a : R => α • a))
    (hd : W.At (up h) (fun i w => y i w - α • x i w))
    (ht : t ≤ h)
    (hy : W.At (up t) (fun i w => g (y i w))) :
    W.At (up t) (fun i w => g (x i w)) :=
  image g hi (hd.cool (by simpa using ht)) hy

omit [NumberField K] in
theorem literal_at {h : ℝ} (g : M →ₗ[𝓞 K] (𝓞 K)) (hi : α ≠ 0)
    (hd : W.At (up h) (fun i w => y i w - α • x i w))
    (ht : t ≤ h)
    (hy : W.At (up t) (fun i w => g (y i w))) :
    W.At (up t) (fun i w => g (x i w)) :=
  image_at g (fun _ _ he => mul_left_cancel₀ hi he) hd ht hy

omit [NumberField K] in
theorem residue_at {h : ℝ} (g : M →ₗ[𝓞 K] R)
    (hi : ∃ β : 𝓞 K, ∀ a : R, β • (α • a) = a)
    (hd : W.At (up h) (fun i w => y i w - α • x i w))
    (ht : t ≤ h)
    (hy : W.At (up t) (fun i w => g (y i w))) :
    W.At (up t) (fun i w => g (x i w)) := by
  obtain ⟨β,hβ⟩ := hi
  exact image_at g (Function.LeftInverse.injective (g:=fun x => β • x) hβ) hd ht hy


end
end Erdos137.Scalar.Frame.Cold.Prior
