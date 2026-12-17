import ScalarFrameCarryLeaf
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


namespace Uniform
variable [IsDomain R] (s : Uniform R F) {n N d : ℕ} {g : Gradient}
    {C : Sector} {x : W.Val (fun _ => R)}

theorem seed (hxn : W.Typed C x) (hx₀ : W.At 0 x)
    (hd : d ≤ g.depth) (hn : 0 < n) (hs : g.step*2^d*n = g.span)
    (hx : W.At (up (g.base-g.span + g.bonus*2^d)) x)
    (hi : ∀ i : Fin n, W.At (up (g.base-g.step*2^d*i.val)) (fun r w => s.parse (x r w) n i)) :
    Terms.Ready W g d (leaf n) C (fun r w => s.series N n (x r w)) := by
  have hδ : 0 ≤ (g.depth-(d:ℝ))*g.slack :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hd)) g.slack_pos
  refine ⟨⟨hxn.map (fun _ => s.series N n),hx₀.map (fun _ => s.series N n)⟩,hd,?_,?_⟩
  · rintro (_|i)
    · exact ⟨hs.le,fun _ => hn⟩
    refine ⟨le_trans ?_ hs.le,fun h => by cases h⟩
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast i.isLt.le)
      (mul_nonneg (g.pos.trans g.pos') (by positivity))
  rintro (_|i)
  · refine (hx.map (fun _ x => s.cut N (s.rest x n))).cool ?_
    simp [Gradient.temp,leaf,hs]
    linarith only [hδ]
  refine ((hi i).map (fun _ x => s.cut N (s.lift x))).cool ?_
  simp [Gradient.temp,leaf]
  linarith only [hδ]

theorem leaf_recovery {M X : Type} [Fintype M] {n : M → ℕ}
    {E : M → Type} {x : W.Val (fun _ => X)}
    (d : ℕ) (g : M → Gradient) (digit : (i : M) → X → Fin (n i) → E i)
    (sep : ∀ t r u, (∀ i, digit i (x t r) = digit i (x t u)) → x t r = x t u)
    (width : ∀ i, (g i).step*2^d*n i = (g i).span)
    (base : ∀ i j, (g i).base = (g j).base)
    (span : ∀ i j, (g i).span = (g j).span)
    (bonus : ∀ i j, (g i).bonus ≤ (g j).step)
    (hi : ∀ i, ∀ k : Fin (n i), W.At (up ((g i).base-(g i).step*2^d*k.val))
      (fun t w => digit i (x t w) k)) (j : M) :
    W.At (up ((g j).base-(g j).span+(g j).bonus*2^d)) x := by
  have h : W.At (up ((g j).base-(g j).span+(g j).bonus*2^d))
      (fun t w i => digit i (x t w)) := by
    refine World.at_pi.mpr fun i => World.at_pi.mpr fun k => (hi i k).cool ?_
    have ha : (k.val:ℝ)+1 ≤ n i := by exact_mod_cast k.isLt
    have hb := mul_le_mul_of_nonneg_right (bonus j i) (show (0:ℝ) ≤ 2^d by positivity)
    have hc := mul_le_mul_of_nonneg_left ha
      (mul_nonneg ((g i).pos.trans (g i).pos') (show (0:ℝ) ≤ 2^d by positivity))
    simp [base j i,span j i]
    linarith only [hb,hc,width i]
  exact h.of_factors (.of_forall fun t r u he => sep t r u (congrFun he))

end Uniform

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
