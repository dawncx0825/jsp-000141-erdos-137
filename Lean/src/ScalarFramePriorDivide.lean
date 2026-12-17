import ScalarFramePriorImage
namespace Erdos137.Scalar.Frame.Cold.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Shadow
open scoped Classical BigOperators
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
  {K : Type} [Field K] [NumberField K] {t : ℝ}



variable {M : Type} [AddCommGroup M] [Module (𝓞 K) M] {α : 𝓞 K}
  {c : Cut} {m : ℕ}

def Allowed (α : 𝓞 K) (m : ℕ) : Prop :=
  (m = 0 ∧ α ≠ 0) ∨ ∃ β : 𝓞 K, (m : 𝓞 K) ∣ β * α - 1

theorem divide {x : W.Val (fun _ => 𝓞 K)}
    (ha : Allowed α m) (ht : W.Typed c.I x) (hf : W.At 0 x)
    (hs : W.HasTapMod c t m (fun i w => α*x i w)) : W.HasTapMod c t m x := by
  rcases ha with ⟨rfl,hα⟩ | ⟨β,z,hz⟩
  · exact hs.of_mul hα
  refine ⟨ht,hf,?_⟩
  intro G _ _ φ hφ
  refine ((hs.mul_left β).send φ hφ).congr (.of_forall fun i => funext fun w => ?_)
  have he : β * (α*x i w) = x i w + m • (z * x i w) := by
    rw [nsmul_eq_mul,← mul_assoc,← mul_assoc (m : 𝓞 K),← hz]
    ring
  rw [he,map_add,hφ,add_zero]

theorem tap_back {x y : W.Val (fun _ => M)} {h : ℝ}
    (g : M →ₗ[𝓞 K] 𝓞 K) (ha : Allowed α m)
    (ht : W.Typed c.I (fun i w => g (x i w))) (hf : W.At 0 (fun i w => g (x i w)))
    (hd : W.At (up h) (fun i w => y i w - α • x i w))
    (hu : t ≤ h)
    (hy : W.HasTapMod c t m (fun i w => g (y i w))) :
    W.HasTapMod c t m (fun i w => g (x i w)) := by
  let s := fun i w => g (y i w) - α*g (x i w)
  have hb : W.At (up h) s :=
    (hd.map (fun _ => g)).congr (.of_forall fun i => funext fun w => by simp [s])
  have hs : W.HasTapMod c t m s :=
    World.hasTapMod_of_at (hy.typed.sub (ht.map (fun _ a => α*a)))
      (hy.floor.sub (hf.map (fun _ a => α*a))) hb (fun _ _ => by simpa using hu)
  exact divide ha ht hf ((hy.sub hs).congr
    (.of_forall fun i => funext fun w => by simp [s]))


end
end Erdos137.Scalar.Frame.Cold.Prior
