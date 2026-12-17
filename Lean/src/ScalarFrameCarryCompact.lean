import ScalarFrameCarryPack
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]

variable {K X S : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
    [Finite S] {A : Env X} {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
    {I J : Type} [Fintype I] [Fintype J] {m n : ℕ} {a : Angle} {H ℓ : ℝ}
    {x : X → I → R} {y : X → J → R}


namespace Compact
open Jets
variable (b : Module.Basis S ℤ (𝓞 K))
  (f : Vec K m →+ (I × J → R)) (hf : Function.Surjective f)
  (hx : A.Typed a.left x) (hy : A.Typed a.right y) (hh : 0 ≤ H) (hs : 0 ≤ ℓ)

def inputs (x : X → I → R) (y : X → J → R) (z : X) := Bundle.small f hf (fun i => x z i.1 * y z i.2)

omit [Finite S] [Finite X] [Nonempty X] [Fintype I] [Fintype J] in
include hx hy in
theorem valid : A.Typed (output a).I (inputs (x:=x) (y:=y) f hf) := by
  intro z w h
  exact congrArg (Bundle.small f hf) (funext fun i =>
    congrArg₂ (· * ·) (congrFun ((hx.mono a.left_le) h) i.1)
      (congrFun ((hy.mono a.right_le) h) i.2))

def stage := place b (valid f hf hx hy) hh hs
def result := f ∘ value b (valid f hf hx hy) hh hs

omit [Fintype I] [Fintype J] in
theorem result_typed : (stage b f hf hx hy hh hs).env.Typed a.mid (result b f hf hx hy hh hs) :=
  (value_typed b (valid f hf hx hy) hh hs).post f

theorem read [Finite R] (L : ScaledModel v κ) (W : World L.series)
    (z : W.Val (fun _ => (stage b f hf hx hy hh hs).Y))
    (hz : W.Sees ((stage b f hf hx hy hh hs).aux.read L) z) :
    Terms.Gate W a
      (fun i w => x ((stage b f hf hx hy hh hs).proj (z i w)))
      (fun i w => y ((stage b f hf hx hy hh hs).proj (z i w)))
      (fun i w => result b f hf hx hy hh hs (z i w)) H := by
  have hr := (value_read b (valid f hf hx hy) hh hs z (α:=1)
    (by rw [Test.scale_one];exact hz)).2
  rw [one_mul] at hr
  let r := fun i w => inputs (x:=x) (y:=y) f hf ((stage b f hf hx hy hh hs).proj (z i w))
    - value b (valid f hf hx hy) hh hs (z i w)
  have ht := send_vector (W:=W) (u:=r) (J:=output a) (t:=H) f hr
  intro i j
  have hd := (World.has_mask_pi (X:=fun (_ : I × J) _ => R) a.mid_le _).mp ht (i,j)
  refine hd.congr (.of_forall fun k => funext fun w => ?_)
  change f (r k w) (i,j) = _
  dsimp only [r,inputs,result,Function.comp_apply]
  rw [map_sub,Bundle.small_eq]
  rfl

omit [Nonempty X] [Finite S] in
theorem bound [Finite R] :
    radius (RingOfIntegers.basis K) (inputs f hf x y) ≤
      Fintype.card (I × J) * log (Nat.card R) := by
  have hp : 1 ≤ (Nat.card (I × J → R):ℝ) :=
    by exact_mod_cast Nat.card_pos (α:=I × J → R)
  have h := radius_le (RingOfIntegers.basis K) (inputs f hf x y)
    (Real.log_nonneg hp) (fun z => Bundle.small_bound f hf _)
  rw [Nat.card_fun,Nat.card_eq_fintype_card (α:=I × J),Nat.cast_pow,Real.log_pow] at h
  exact h

end Compact

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
