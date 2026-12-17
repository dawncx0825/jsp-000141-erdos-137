import ScalarFrameShadowJoin
import ScalarFrameBranch

namespace Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice SectorTap Cone NumberField Finset Filter Jets
open scoped Classical BigOperators
noncomputable section
variable {K X P S : Type} [Field K] [NumberField K]
  {n : ℕ} {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
  {e h : ℝ} {weight : P → ℝ} {I : P → Fin n → Sector}
  {d : ℕ} {T U : Finset P} {J : Sector}


abbrev Vec (K : Type) [Field K] (n : ℕ) := Fin n → 𝓞 K

def lin (p y : Vec K n) := ∑ j, p j * y j

structure Bil (K : Type) [Field K] (n : ℕ) where
  m : ℕ
  fst : Fin n → Fin m → Vec K n
  snd : Fin n → Fin m → Vec K n

def Bil.prod (B : Bil K n) (y z : Vec K n) : Vec K n :=
  fun i => ∑ j, lin (B.fst i j) y * lin (B.snd i j) z

inductive Circuit (K P : Type) [Field K] (n : ℕ) (e : ℝ)
    (weight : P → ℝ) (I : P → Fin n → Sector) :
    ℕ → Finset P → Sector → Type
  | leaf {d : ℕ} {J : Sector} (l : P) (hw : weight l = 1/(2:ℝ)^d)
      (hi : ∀ i, I l i = J) (M : Fin n → Vec K n) :
      Circuit K P n e weight I d {l} J
  | gate {d : ℕ} {T U : Finset P} (a : Angle) (he : a.η ≤ e) (hd : Disjoint T U)
      (y : Circuit K P n e weight I (d+1) T a.left)
      (z : Circuit K P n e weight I (d+1) U a.right)
      (B : Bil K n) :
      Circuit K P n e weight I d (T ∪ U) a.mid

variable {x : P → Fin n → Observation W}

theorem linear (p : Vec K n) {y : W.Val (fun _ => Vec K n)}
    (hy : ∀ i, Branch W e weight I x h d T J (fun l w => y l w i)) :
    Branch W e weight I x h d T J (fun l w => lin p (y l w)) := by
  unfold lin
  generalize (univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact .tap World.hasTapMod_zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact .add (.smul (hy i) (p i)) ih

theorem bilinear (a : Angle) (he : a.η ≤ e) (hd : Disjoint T U)
    (B : Bil K n) {y z u : W.Val (fun _ => Vec K n)}
    (hy : ∀ i, Branch W e weight I x h (d+1) T a.left (fun l w => y l w i))
    (hz : ∀ i, Branch W e weight I x h (d+1) U a.right (fun l w => z l w i))
    (ht : W.Typed a.mid u)
    (hc : ∀ i, W.HasTapMod (output a) (levelTop h d) 0
      (fun l w => B.prod (y l w) (z l w) i - u l w i)) (i : Fin n) :
    Branch W e weight I x h d (T ∪ U) a.mid (fun l w => u l w i) := by
  refine .gate a he hd (fun j => linear (B.fst i j) hy) (fun j => linear (B.snd i j) hz)
    (ht.map (fun _ t => t i)) ?_
  refine (hc i).neg.congr (.of_forall fun l => funext fun w => ?_)
  simp [Finset.sum_apply,Bil.prod]

end
end Erdos137.Scalar.Frame.Cold.Shadow
