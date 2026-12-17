import ScalarFramePriorBothGates
import OAI.NumberTheory.Beal.Segre.Read
namespace Erdos137.Scalar.Frame.Cold.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter
open Real (log sqrt)
open scoped Classical BigOperators
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {X Y Z : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  [Finite Z] [Nonempty Z] {A : Env X} {B : Env Y} {C : Env Z}

  {F : Type} [Field F] [Finite F] {n : ℕ} {t : ℝ}

def separate (F : Type) (n : ℕ) :
    (Bool × Fin n → F) ≃ (Fin n → F) × (Fin n → F) where
  toFun x := ((fun j => x (false,j)),fun j => x (true,j))
  invFun x := fun i => cond i.1 (x.2 i.2) (x.1 i.2)
  left_inv x := funext (fun ⟨b,i⟩ => by cases b <;> rfl)
  right_inv x := rfl

omit [Field F] [Finite F] in
theorem separate_iso (a : Angle) : (Segre.env a n F).IsIso
    ((Env.atom a.left (Fin n → F)).prod (Env.atom a.right (Fin n → F))) (separate F n) := by
  intro I x y
  constructor
  · exact fun h => ⟨fun h' => funext fun i => h (false,i) h',fun h' => funext fun i => h (true,i) h'⟩
  intro h i
  rcases i with ⟨_|_,j⟩
  · exact fun h' => congrFun (h.1 h') j
  exact fun h' => congrFun (h.2 h') j

def convolve (x y : Fin n → F) (i : Fin (2*n)) :=
  Segre.coeff ((separate F n).symm (x,y)) i

omit [Finite F] in
theorem convolve_left (x y z : Fin n → F) :
    convolve (x-y) z = convolve x z - convolve y z := by
  funext i
  simp [convolve,Segre.coeff,separate,sub_mul,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  split <;> simp

omit [Finite F] in
theorem convolve_right (x y z : Fin n → F) :
    convolve x (y-z) = convolve x y - convolve x z := by
  funext i
  simp [convolve,Segre.coeff,separate,mul_sub,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  split <;> simp

theorem segre_le (a : Angle) (n : ℕ) (F : Type) [Field F] [Finite F] :
    (Segre.taps L a n F t).cost ≤ (fresh L a t (convolve (F:=F) (n:=n))).cost := by
  have hs := separate_iso (F:=F) (n:=n) a
  rw [← Read.cost_comap (.of_forall fun _ => hs)]
  refine Read.cost_mono (Read.le_iff.mpr fun W w hw => ?_)
  obtain ⟨ha,hb⟩ := (World.sees_comap (.of_forall fun _ => hs.local)).mp hw
  have hL : (Env.atom a.left (Fin n → F)).Typed a.left id := Env.typed_atom
  have hR : (Env.atom a.right (Fin n → F)).Typed a.right id := Env.typed_atom
  have hg := ((jointGate_seen convolve a.left_le a.right_le hL hR ⊥ ⊥ hb.assigns).mp hb).2
  rw [Segre.taps,Segre.sees_outputs]
  refine ⟨ha,fun i => ?_⟩
  let j : Fin (2*n) := ⟨i.val,by omega⟩
  have h := (World.has_mask_pi (X:=fun (_ : Fin (2*n)) _ => F) a.mid_le _).mp hg j
  simpa only [id_eq,convolve,Prod.mk.eta,Equiv.symm_apply_apply,Segre.prodCoeff,j] using! h

end
end Erdos137.Scalar.Frame.Cold.Prior
