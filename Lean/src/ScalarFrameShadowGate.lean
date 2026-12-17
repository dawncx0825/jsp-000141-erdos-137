import ScalarFrameShadowRuntime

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
  {c : Cut} {f : X → Vec K n}

def place (hf : A.Typed c.I f) (hh : 0 ≤ h) (hs : 0 ≤ ℓ) : Stage K A :=
  Stage.box b hf (fun _ => radius b f) ℓ hh (radius_nonneg b f) hs
    (fun _ => radius_nonneg b f) (fun _ => le_rfl) (fits b f)

def value (hf : A.Typed c.I f) (hh : 0 ≤ h) (hs : 0 ≤ ℓ) :
    (place b hf hh hs).Y → Vec K n := fun z => z.2.val b

theorem value_typed (hf : A.Typed c.I f) (hh : 0 ≤ h) (hs : 0 ≤ ℓ) :
    (place b hf hh hs).env.Typed c.J (value b hf hh hs) := by
  intro z t h
  exact congrArg (Box.val b) (h.2 le_rfl)

theorem value_bound (hf : A.Typed c.I f) (hh : 0 ≤ h) (hs : 0 ≤ ℓ)
    (z : (place b hf hh hs).Y) (i : Fin n) (j : S) :
    |(b.equivFun (value b hf hh hs z i) j : ℝ)| ≤ Real.exp (radius b f + ℓ + ℓ + ℓ) :=
  z.2.val_bound b i j

theorem value_read (hf : A.Typed c.I f) (hh : 0 ≤ h) (hs : 0 ≤ ℓ)
    (z : W.Val (fun _ => (place b hf hh hs).Y)) {α : ℝ}
    (hz : W.Sees (((place b hf hh hs).aux.scale α).read L) z) :
    W.Typed c.J (fun i w => value b hf hh hs (z i w)) ∧
    ∀ j, W.HasTapMod c (α*h) 0
      (fun i w => f ((place b hf hh hs).proj (z i w)) j - value b hf hh hs (z i w) j) := by
  refine ⟨hz.assigns.typed (.of_forall fun _ => value_typed b hf hh hs),?_⟩
  change W.Sees (((tests b hf (fun _ => radius b f) ℓ h).scale α).read L) z at hz
  rw [scaled] at hz
  exact ((see b hf _ ℓ L).mp hz).2

namespace Runtime
variable (a : Angle)
  (Y : Runtime A x e h weight I (d+1) T a.left)
  (Z : Runtime Y.work.env (through x Y.work) e h weight I (d+1) U a.right)
  (B : Bil K n)

def product (z : Z.work.Y) := B.prod (Y.out (Z.work.proj z)) (Z.out z)

theorem product_typed : Z.work.env.Typed (output a).I (product a Y Z B) := by
  intro z t hz
  unfold product
  rw [Y.typed.mono a.left_le (Z.work.loc hz), Z.typed.mono a.right_le hz]

theorem level_nonneg (hh : 0 ≤ h) (d : ℕ) : 0 ≤ levelTop h d :=
  mul_nonneg (by positivity) hh

def gate (hh : 0 ≤ h) (hs : 0 ≤ ℓ) (he : a.η ≤ e) (hd : Disjoint T U) :
    Runtime A x e h weight I d (T ∪ U) a.mid where
  work := (Y.work.join Z.work).join
    (place b (product_typed a Y Z B) (level_nonneg hh d) hs)
  out := value b (product_typed a Y Z B) (level_nonneg hh d) hs
  typed := value_typed b (product_typed a Y Z B) (level_nonneg hh d) hs
  ok := by
    intro v κ L W z α hz i
    let R := place b (product_typed a Y Z B) (level_nonneg hh d) hs
    obtain ⟨h₁,h₂⟩ := ((Y.work.join Z.work).join_seen R z hz)
    obtain ⟨h₃,h₄⟩ := Y.work.join_seen Z.work _ h₁
    have h₅ := value_read b (product_typed a Y Z B) (level_nonneg hh d) hs z h₂
    have h₆ := Y.ok L W _ h₃
    have h₇ := Z.ok L W _ h₄
    refine bilinear a he hd B (y:=fun l w => Y.out (Z.work.proj (R.proj (z l w))))
      (z:=fun l w => Z.out (R.proj (z l w))) h₆ h₇ h₅.1 ?_ i
    rw [show levelTop (α*h) d = α*levelTop h d by unfold levelTop; ring]
    exact h₅.2

end Runtime

end
end Erdos137.Scalar.Frame.Cold.Shadow
