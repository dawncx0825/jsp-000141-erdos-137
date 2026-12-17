import ScalarFramePriorDivide
import OAI.NumberTheory.Beal.WindowPrice.Sees
namespace Erdos137.Scalar.Frame.Cold.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Shadow
open scoped Classical BigOperators
noncomputable section
variable {K X : Type} [Field K] [NumberField K] [Finite X] [Nonempty X] {A : Env X}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}

variable {M R : Type} [AddCommGroup M] [Module (𝓞 K) M] [Fintype R] {J : Sector}
  {W : World L.series} {Y : Type} [Finite Y] [Nonempty Y] {B : Env Y}

structure Query (K M : Type) [Field K] [AddCommGroup M] [Module (𝓞 K) M] (J : Sector) where
  g : M →ₗ[𝓞 K] 𝓞 K
  cut : Cut
  narrow : J ≤ cut.I
  m : ℕ
  t : ℝ

variable (r : R → Query K M J)
  {x : X → M} (hx : A.Typed J x) {y : Y → M} (hy : B.Typed J y)

def outputs : Test K A :=
  ∑ j, Test.tap ⟨(r j).cut,(r j).g ∘ x,
    (hx.mono (r j).narrow).post (r j).g,(r j).m⟩ (r j).t

theorem read_outputs {z : W.Val (fun _ => X)} (ha : W.Assigns (fun _ => A) z) :
    W.Sees ((outputs r hx).read L) z ↔
      ∀ j, W.HasTapMod (r j).cut (r j).t (r j).m (fun i w => (r j).g (x (z i w))) := by
  simp only [outputs,Test.read_sum,Test.read_tap,World.sees_finset_sup,Tap.sees_read,ha,
    true_and,Finset.mem_univ,forall_true_left,Function.comp_apply]

set_option maxHeartbeats 450000 in
theorem restored_outputs {z : W.Val (fun _ => X)} {z' : W.Val (fun _ => Y)}
    (ha : W.Assigns (fun _ => A) z) {α : 𝓞 K} {h : ℝ}
    (hα : ∀ j, Allowed α (r j).m) (ht : ∀ j, (r j).t ≤ h)
    (hd : W.At (up h) (fun i w => y (z' i w) - α • x (z i w)))
    (hs : W.Sees ((outputs r hy).read L) z') : W.Sees ((outputs r hx).read L) z := by
  refine (read_outputs r hx ha).mpr fun j =>
    tap_back (x:=fun i w => x (z i w)) (y:=fun i w => y (z' i w))
      (c:=(r j).cut) (r j).g (hα j) ?_ ?_ hd (ht j) ((read_outputs r hy hs.assigns).mp hs j)
  · exact (ha.typed (.of_forall fun _ => hx)).map (fun _ => (r j).g) |>.mono (r j).narrow
  exact ha.zero.map (fun _ z => (r j).g (x z))

end
end Erdos137.Scalar.Frame.Cold.Prior
