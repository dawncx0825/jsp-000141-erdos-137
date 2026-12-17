import ScalarFrameShadowWidth

namespace Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice SectorTap Cone NumberField Finset Filter Jets
open scoped Classical BigOperators
noncomputable section
variable {K X P S : Type} [Field K] [NumberField K]
  {n : ℕ} {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
  {e h : ℝ} {weight : P → ℝ} {I : P → Fin n → Sector}
  {d : ℕ} {T U : Finset P} {J : Sector}

variable [Fintype S] (b : Module.Basis S ℤ (𝓞 K))
  {Y : P → ℝ} {ℓ : ℝ}


variable [Finite X] [Nonempty X] {A : Env X} {x : P → X → Vec K n}
  (hh : 0 ≤ h) (hs : 0 ≤ ℓ) (hY : ∀ l, 0 ≤ Y l)


include hY in
theorem Circuit.output_bound (C : Circuit K P n e weight I d T J)
    (ht : ∀ l i, A.Typed (I l i) (fun y => x l y i))
    (hy : ∀ l t i, Within b (Y l) (x l t i))
    (t : (C.run b hh hs ht).work.Y) (i : Fin n) :
    Within b (C.width b Y ℓ) ((C.run b hh hs ht).out t i) := by
  induction C generalizing X i with
  | leaf l _ _ M =>
    exact Within.mono b (within_lin b (M i) (hy l t))
      (add_le_add_right (le_worst (fun j => coeffCost b (M j)) i) _)
  | @gate d T U a he hd C D B ih ik =>
    let V := C.run b hh hs ht
    let W := D.run b hh hs (through_typed ht V.work)
    let f := Runtime.product a V W B
    have hr : radius b f ≤ C.width b Y ℓ + D.width b Y ℓ + increment b B := by
      refine radius_le b f (add_nonneg (add_nonneg (C.width_nonneg b hY hs)
        (D.width_nonneg b hY hs)) (increment_nonneg b B)) fun z j => ?_
      exact within_product b B (ih ht hy (W.work.proj z))
        (ik (through_typed ht V.work) (fun l s => hy l (V.work.proj s)) z) j
    exact Within.mono b (value_bound b (Runtime.product_typed a V W B)
      (Runtime.level_nonneg hh d) hs t i)
      (add_le_add_left (add_le_add_left (add_le_add_left hr _) _) _)

include hY in
theorem Circuit.root_bound (C : Circuit K P n e weight I d T J)
    (ht : ∀ l i, A.Typed (I l i) (fun y => x l y i))
    (hy : ∀ l t i, Within b (Y l) (x l t i)) (hc : 2 ≤ T.card) :
    (C.factors b hh hs ht hc).R ≤ C.width b Y ℓ := by
  cases C with
  | leaf => simp at hc
  | @gate d T U a he hd C D B =>
    let V := C.run b hh hs ht
    let W := D.run b hh hs (through_typed ht V.work)
    refine add_le_add_left (add_le_add_left (add_le_add_left ?_ _) _) _
    refine radius_le b (Runtime.product a V W B)
      (add_nonneg (add_nonneg (C.width_nonneg b hY hs)
        (D.width_nonneg b hY hs)) (increment_nonneg b B)) fun z j => ?_
    exact within_product b B (C.output_bound b hh hs hY ht hy (W.work.proj z))
      (D.output_bound b hh hs hY (through_typed ht V.work)
        (fun l s => hy l (V.work.proj s)) z) j

end
end Erdos137.Scalar.Frame.Cold.Shadow
