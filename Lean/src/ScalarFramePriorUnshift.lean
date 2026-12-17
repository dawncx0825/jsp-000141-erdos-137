import ScalarFramePriorFieldEnd
namespace Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Profile Real
open scoped Classical BigOperators
noncomputable section
variable {K Q R : Type} [Field K] [NumberField K] [Fintype Q] [Fintype R]
    {n : ℕ} {J : Sector} {B : WindowPrice.System K} {h δ ε : ℝ}

variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {Z X : Type} [Finite X] [Nonempty X]
    {A : Env X}

private theorem paid {G : Type} [AddCommGroup G] (x y z a : G) :
    ((x+x+(x+x))-(y+y)-z)+a =
      ((x+a)+(x+a)+((x+a)+(x+a)))-((a+y)+(a+y))-(a+z) := by abel

set_option maxHeartbeats 360000 in
theorem unshifted (p q : Ramp L.series A) {s c first second third shift : ℝ}
    (D S : Read L.series (fun _ => A)) (hs : 0 ≤ shift)
    (transfer : q.read s ≤ p.read s)
    (upper : ((p.read (2*s)).cost ≤
      (Read.tap (up shift) (fun _ => id) : Read L.series (fun _ => A)).cost +
        Asymptotic.const L.U (2*s*c + second)))
    (reverse : ((q.read (-s)).cost ≤
      (Read.tap (up shift) (fun _ => id) : Read L.series (fun _ => A)).cost +
        Asymptotic.const L.U (-s*c + third)))
    (start : D.raise shift ≤ q.read 0) (finish : p.read 0 ≤ S.raise shift)
    (initial : Asymptotic.const L.U first ≤ D.cost) :
    Asymptotic.const L.U (4*first - 2*third - second) ≤ S.cost := by
  let a := (Read.tap (up shift) (fun _ => id) : Read L.series (fun _ => A)).cost
  have h₁ := (p.twice (i:=0) (k:=2*s) (j:=s) (by ring)).trans
    (add_le_add (Read.cost_mono finish) upper)
  have h₂ := (add_le_add (Read.cost_mono start) (Read.cost_mono start)).trans
    ((q.twice (i:=s) (k:= -s) (j:=0) (by ring)).trans
      (add_le_add (Read.cost_mono transfer) reverse))
  rw [Read.cost_raise S hs] at h₁
  rw [Read.cost_raise D hs] at h₂
  have h₃ := (add_le_add (add_le_add initial (le_refl a)) (add_le_add initial (le_refl a))).trans h₂
  rw [← add_le_add_iff_right a]
  refine le_trans ?_ (extrapolate _ _ _ _ _ h₁ h₃)
  rw [show 4*first-2*third-second =
    first+first+(first+first)-((-s*c+third)+(-s*c+third))-(2*s*c+second) by ring]
  rw [map_sub,map_sub,map_add,map_add, map_add _ (-s*c+third)]
  exact (paid _ _ _ _).le

end
end Erdos137.Scalar.Frame.Cold.Prior
