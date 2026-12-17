import ScalarFrameShadowRun

namespace Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice SectorTap Cone NumberField Finset Filter Jets
open scoped Classical BigOperators
noncomputable section
variable {K X P S : Type} [Field K] [NumberField K]
  {n : ℕ} {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
  {e h : ℝ} {weight : P → ℝ} {I : P → Fin n → Sector}
  {d : ℕ} {T U : Finset P} {J : Sector}

variable [Finite X] [Nonempty X] {A : Env X} {x : P → X → Vec K n}


variable [Finite S] (b : Module.Basis S ℤ (𝓞 K)) {ℓ : ℝ}

abbrev Digit (S : Type) (R : ℝ) := Box S (fun _ : Unit => R)

def pieces (S : Type) (n : ℕ) (R : ℝ) :
    Box S (fun _ : Fin n => R) ≃ (Fin n → Digit S R) where
  toFun x i t := x (i,t.2)
  invFun y t := y t.1 ((),t.2)
  left_inv _ := rfl
  right_inv _ := rfl

structure Factors (b : Module.Basis S ℤ (𝓞 K)) (Y : Type) (f : Y → Vec K n) where
  Z : Type
  [fin : Finite Z]
  [ne : Nonempty Z]
  R : ℝ
  pos : 0 ≤ R
  split : Y ≃ Z × (Fin n → Digit S R)
  val : ∀ y i, f y i = ((split y).2 i).val b ()

attribute [instance] Factors.fin Factors.ne

section
variable (a : Angle)
  (Y : Runtime A x e h weight I (d+1) T a.left)
  (Z : Runtime Y.work.env (through x Y.work) e h weight I (d+1) U a.right)
  (B : Bil K n)

def gate_factors (hh : 0 ≤ h) (hs : 0 ≤ ℓ) (he : a.η ≤ e) (hd : Disjoint T U) :
    Factors b _ (Runtime.gate b a Y Z B hh hs he hd).out where
  Z := Z.work.Y
  R := radius b (Runtime.product a Y Z B) + ℓ + ℓ + ℓ
  pos := add_nonneg (add_nonneg (add_nonneg (radius_nonneg b _) hs) hs) hs
  split := Equiv.prodCongr (Equiv.refl _) (pieces S n _)
  val _ _ := rfl

end

def Circuit.factors (hh : 0 ≤ h) (hs : 0 ≤ ℓ)
    (C : Circuit K P n e weight I d T J)
    (ht : ∀ l i, A.Typed (I l i) (fun y => x l y i))
    (hc : 2 ≤ T.card) : Factors b _ (C.run b hh hs ht).out := by
  cases C with
  | leaf => simp at hc
  | gate a he hd C D B =>
    let Y := C.run b hh hs ht
    let Z := D.run b hh hs (through_typed ht Y.work)
    exact gate_factors b a Y Z B hh hs he hd

end
end Erdos137.Scalar.Frame.Cold.Shadow
