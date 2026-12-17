import UpChebPriceStitch
namespace Erdos137.PrimeSplit
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Filter Real Finset NumberField Erdos137.Up Erdos137.Price
open NeutralSubstitution (logBand logBand_lo logBand_hi)
open scoped Topology Classical
noncomputable section

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {b : ℝ} (m : Mesh b) (V : Actual E) (σ : Gal(E/ℚ))
    {M : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M)

omit [IsGalois ℚ E] in
theorem returns.repeat_at {g a : ℝ} (hg : 0 < g)
    (h : ∀ᶠ t : ℝ in atTop, returns m V σ a (logBand hg t))
    (n : ℕ) (hn : 0 < (n:ℝ)*g) :
    ∀ᶠ t : ℝ in atTop, returns m V σ a (logBand hn t) := by
  induction n with
  | zero => simp at hn
  | succ n ih =>
    by_cases h₀ : n = 0
    · subst n
      simpa using h
    have hn' : 0 < (n:ℝ)*g := by positivity
    filter_upwards [ih hn', (tendsto_atTop_add_const_right atTop ((n:ℝ)*g) tendsto_id).eventually h]
      with t h₁ h₂
    refine returns.join (D₁:=logBand hn' t) (D₂:=logBand hg (t+n*g)) rfl ?_ ?_ h₁ h₂
    · simp [exp_add,mul_comm]
    · simp only [logBand_hi,Nat.cast_succ,add_mul,one_mul,exp_add]
      ring

theorem old_length (h : Distribution E) (hk : ∀ g, knots 1 b (V g) ⊆ m.s)
    (hb : ∀ g u, 0 < u → (V g).eval u = 0 ∨ (V g).eval u = 1)
    {ε : ℝ} (he : 0 < ε) {w : ℝ} (hw : 0 < w) :
    ∀ᶠ t : ℝ in atTop, returns m V σ
      ((packet hζ 1 b V).R / Fintype.card Gal(E/ℚ) - ε) (logBand hw t) := by
  have ht : Tendsto (fun n : ℕ => w / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨n,hn,h'⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (ht.eventually (sparse_at m V σ hζ h hk hb he))).exists
  have hg : 0 < w/(n:ℝ) := by positivity
  have h₁ : ∀ᶠ t : ℝ in atTop, returns m V σ
      ((packet hζ 1 b V).R / Fintype.card Gal(E/ℚ) - ε) (logBand hg t) := by
    filter_upwards [h' hg] with t h₂
    intro U hu
    obtain ⟨f,hf,hr⟩ := h₂ U hu
    refine ⟨f,fun v => .single (hf v),?_⟩
    rw [Band.len_eq,logBand_hi,logBand_lo,← exp_add,log_exp,log_exp,add_sub_cancel_right]
    exact hr
  have h₂ := returns.repeat_at m V σ hg h₁ n (by positivity)
  simpa only [mul_div_cancel₀ _ (show (n:ℝ) ≠ 0 by positivity)] using h₂

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.old_length
