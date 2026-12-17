import ScalarFramePriorGate

namespace Erdos137.Scalar.Frame.Cold.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Shadow
open scoped Classical BigOperators
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
  {K : Type} [Field K] [NumberField K] {t : ℝ}

variable {P : Type} {n d : ℕ} {e h : ℝ} {w : P → ℝ} {I : P → Fin n → Sector}
    {T U : Finset P} {J : Sector} {x y : P → Data W K n}


def Term (W : World L) (x : P → Data W K n) (h : ℝ)
    (C : Circuit K P n e w I d T J) : Data W K n → Prop := by
  induction C with
  | leaf l _ _ M => exact fun z => z = (fun t u i => lin (M i) (x l t u))
  | @gate d T U a he hd C D B ih ik =>
    exact fun o => ∃ r s, ih r ∧ ik s ∧ W.Typed a.mid o ∧ W.At 0 o ∧
      ∀ j, W.HasTapMod (output a) (levelTop h d) 0
        (fun t u => B.prod (r t u) (s t u) j - o t u j)

theorem Term.move (hh : 0 ≤ h) (p : P → 𝓞 K) {C : Circuit K P n e w I d T J}
    {r s : Data W K n} (hx : Term W x h C r) (hy : Term W y h C s)
    (hp : ∀ l ∈ T, ∀ k, w l = 1/(2:ℝ)^k → ∀ i,
      Mate W (I l i) (levelTop h k) (p l) (fun t u => x l t u i) (fun t u => y l t u i)) :
    Matched W J (levelTop h d) (∏ l ∈ T, p l) r s := by
  induction C generalizing r s with
  | @leaf d J l hw hi M =>
    change r = (fun t u i => lin (M i) (x l t u)) at hx
    change s = (fun t u i => lin (M i) (y l t u)) at hy
    subst r s
    rw [prod_singleton]
    have hm : Matched W J (levelTop h d) (p l) (x l) (y l) :=
      fun i => by rw [← hi i];exact hp l (by simp) d hw i
    exact fun i => weighted hm (M i)
  | @gate d T U a he hd C D B ih ik =>
      obtain ⟨r₁,r₂,hr,hs,ht,hf,hc⟩ := hx
      obtain ⟨s₁,s₂,hr',hs',ht',hf',hc'⟩ := hy
      have ha := ih hr hr' (fun l hl => hp l (mem_union_left _ hl))
      have hb := ik hs hs' (fun l hl => hp l (mem_union_right _ hl))
      rw [level_step] at ha hb
      rw [prod_union hd]
      exact gate a (Runtime.level_nonneg hh d) B ha hb ht ht' hf hf' hc hc'

end
end Erdos137.Scalar.Frame.Cold.Prior
