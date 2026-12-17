import ScalarFrameCarryReady
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
  {I J : Type} [Fintype I] [Fintype J]
  {t b c h : ℝ}


namespace Terms
variable [Finite R] [Finite F]
  {x : W.Val (fun _ => I → R)} {y : W.Val (fun _ => J → R)}
  {z : W.Val (fun _ => I × J → R)} {a : Angle}

theorem Gate.send {B : Type} [Finite B] [AddCommGroup B] (hg : Gate W a x y z h)
    (ht : t ≤ h) (f : (I × J → R) →+ B) :
    W.Has (mask a.all a.mid t B)
      (fun r w => f (fun i => x r w i.1*y r w i.2 - z r w i)) := by
  have hv : W.Has (mask a.all a.mid h (I × J → R))
      (fun r w i => x r w i.1*y r w i.2 - z r w i) :=
    (World.has_mask_pi (X:=fun (_ : I × J) _ => R) a.mid_le _).mpr
      (fun i => hg i.1 i.2)
  exact (hv.mask_map a.mid_le (fun _ => f)).mono
    (ProbeCalculus.Probe.mask_mono a.mid_le (by intro r _; simpa using ht))

variable (p : Terms I) (q : Terms J)

def evaluation (T : R) : (I → R) →+ R where
  toFun := p.total T
  map_zero' := by simp [total]
  map_add' := by simp [total,mul_add,Finset.sum_add_distrib]

theorem Gate.total_mask (hg : Gate W a x y z h) (ht : t ≤ h) (T : R) :
    W.Has (mask a.all a.mid t R) (fun r w =>
      p.total T (x r w) * q.total T (y r w) - (p.join q).total T (z r w)) := by
  refine (hg.send ht ((p.join q).evaluation T)).congr (.of_forall fun i => funext fun w => ?_)
  rw [← p.product q]
  exact map_sub ((p.join q).evaluation T) (fun j => x i w j.1 * y i w j.2) (z i w)

def fieldEval (r : R →+* F) (n : ℕ) : (I → R) →+ (Fin n → F) where
  toFun := fun x => p.packet n (r ∘ x)
  map_zero' := funext fun _ => by simp [packet,coeff]
  map_add' := fun _ _ => funext fun _ => by simp [packet,coeff,Finset.sum_add_distrib]

theorem Gate.field_mask {n : ℕ} (hg : Gate W a x y z h) (ht : t ≤ h)
    (r : R →+* F) (hp : p.Short n) (hq : q.Short n) :
    W.Has (mask a.all a.mid t (Fin (2*n) → F)) (fun i w =>
      convolve (p.fieldEval r n (x i w)) (q.fieldEval r n (y i w)) -
        (p.join q).fieldEval r (2*n) (z i w)) := by
  refine (hg.send ht ((p.join q).fieldEval r (2*n))).congr
    (.of_forall fun i => funext fun w => ?_)
  refine (map_sub ((p.join q).fieldEval r (2*n)) (fun j => x i w j.1 * y i w j.2)
    (z i w)).trans ?_
  refine congrArg (· - _) ?_
  exact (show (p.join q).packet (2*n) (r ∘ (fun j => x i w j.1 * y i w j.2)) =
    convolve (p.packet n (r ∘ x i w)) (q.packet n (r ∘ y i w)) from by
      rw [p.convolve_join q hp hq]
      simp only [Function.comp_def,map_mul])
end Terms

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
