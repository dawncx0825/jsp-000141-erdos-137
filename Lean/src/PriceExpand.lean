import PriceActual

namespace Erdos137.Price
open Real Finset NumberField Erdos137.Shift Pair
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {M : ℕ} [NeZero M]
  {ζ : E} (hζ : IsPrimitiveRoot ζ M) {a X : ℝ}
  {ι : Type*}

structure Spread (s : Finset ι) (c : ι → ℝ) (S : Actual E) (q : ι → Actual E) : Prop where
  eval : ∀ g u, Comb s c ((S g).eval u) (fun i => (q i g).eval u)
  ends : ∀ g a X f, Comb s c ((S g).ends a X f) (fun i => (q i g).ends a X f)

namespace Spread
variable {s : Finset ι} {c : ι → ℝ} {S : Actual E} {q : ι → Actual E} (h : Spread s c S q)
include h

lemma rank (ha : 0 < a) (hx : a ≤ X) :
    Comb s c (galRank a X S) (fun i => galRank a X (q i)) := by
  unfold galRank
  refine Comb.sum _ fun g _ => ?_
  exact Comb.integral (eval_second (S g) ha hx) (fun i => eval_second (q i g) ha hx)
    fun u => (h.eval g u).div (u^2)

lemma logs (ha : 0 < a) (hx : a ≤ X) :
    Comb s c (galLog a X S) (fun i => galLog a X (q i)) := by
  unfold galLog
  refine Comb.sum _ fun g _ => ?_
  exact Comb.integral (eval_first (S g) ha hx) (fun i => eval_first (q i g) ha hx)
    fun u => (h.eval g u).div u

lemma first_input (ha : 0 < a) (hx : a ≤ X) (g : Gal(E/ℚ)) (J : JumpTest) (n : ℕ) :
    Comb s c (contact a X (S g).eval J.eval n) (fun i => contact a X (q i g).eval J.eval n) :=
  Comb.integral (down_eval (S g) J n ha hx) (fun i => down_eval (q i g) J n ha hx)
    fun u => ((h.eval g u).right (J.eval (u/n))).div (u^2)

lemma second_input (ha : 0 < a) (hx : a ≤ X) (g : Gal(E/ℚ)) (J : JumpTest) (n : ℕ) :
    Comb s c (contact a X J.eval (S g).eval n) (fun i => contact a X J.eval (q i g).eval n) :=
  Comb.integral (down_eval J (S g) n ha hx) (fun i => down_eval J (q i g) n ha hx)
    fun u => ((h.eval g (u/n)).left (J.eval u)).div (u^2)

lemma direct_low (ha : 0 < a) (hx : a ≤ X) (T : Actual E) :
    Comb s c (galDirected a X S T) (fun i => galDirected a X (q i) T) := by
  simp only [galDirected,galEdge,localEdge,oriented]
  refine Comb.sum _ fun n _ => Comb.left (Comb.sum _ fun v _ => Comb.left
    (Comb.sum _ fun g _ => Comb.div (Comb.sum _ fun σ _ => ?_) _) _) _
  exact h.second_input ha hx g (T _) n

lemma direct_high (ha : 0 < a) (hx : a ≤ X) (T : Actual E) :
    Comb s c (galDirected a X T S) (fun i => galDirected a X T (q i)) := by
  simp only [galDirected,galEdge,localEdge,oriented]
  refine Comb.sum _ fun n _ => Comb.left (Comb.sum _ fun v _ => Comb.left
    (Comb.sum _ fun g _ => Comb.div (Comb.sum _ fun σ _ => ?_) _) _) _
  exact h.first_input ha hx _ (T g) n

lemma diag (ha : 0 < a) (hx : a ≤ X) (T : Actual E) :
    Comb s c (galDiag hζ a X S T) (fun i => galDiag hζ a X (q i) T) := by
  unfold galDiag localDiag equal
  refine Comb.sum _ fun v _ => Comb.left (Comb.sum _ fun g _ =>
    Comb.div (Comb.left (Comb.sum _ fun σ _ => Comb.left ?_ _) _) _) _
  exact (h.second_input ha hx g (T g) 1).sub (h.second_input ha hx _ (T g) 1)

lemma inf (a X : ℝ) (T : Actual E) :
    Comb s c (meanArch a X S T) (fun i => meanArch a X (q i) T) := by
  simp only [meanArch,expect_eq_sum_div_card,galArch]
  refine Comb.div (Comb.sum _ fun φ _ => Comb.sum _ fun g _ => Comb.add ?_ ?_) _
  · exact h.ends _ _ _ _
  · exact h.ends _ _ _ _

theorem linear (ha : 0 < a) (hx : a ≤ X) (T : Actual E) :
    actual hζ a X S T = ∑ i ∈ s, c i * actual hζ a X (q i) T := by
  have hp := ((h.diag hζ ha hx T).sub (h.direct_low ha hx T)).sub (h.direct_high ha hx T)
  have hm := (((h.rank ha hx).right (galLog a X T)).add
    ((h.logs ha hx).right (galRank a X T))).div (Fintype.card Gal(E/ℚ))
  exact ((h.inf a X T).add hp).add hm

end Spread

variable (ha : 0 < a) (hx : a ≤ X)
include ha hx

theorem actual_weighted (s : Finset ι) (c : ι → ℝ) (q : ι → Actual E) (T : Actual E) :
    actual hζ a X (fun g => JumpTest.sum s fun i => JumpTest.scale (c i) (q i g)) T =
      ∑ i ∈ s, c i * actual hζ a X (q i) T := by
  have h : Spread s c (fun g => JumpTest.sum s fun i => JumpTest.scale (c i) (q i g)) q :=
    ⟨by simp [Comb],by simp [Comb]⟩
  exact h.linear hζ ha hx T

theorem actual_sum (s : Finset ι) (q : ι → Actual E) (T : Actual E) :
    actual hζ a X (fun g => JumpTest.sum s fun i => q i g) T =
      ∑ i ∈ s, actual hζ a X (q i) T := by
  have h : Spread s (fun _ => 1) (fun g => JumpTest.sum s fun i => q i g) q :=
    ⟨by simp [Comb],by simp [Comb]⟩
  simpa using h.linear hζ ha hx T

theorem actual_scale (c : ℝ) (S T : Actual E) :
    actual hζ a X (fun g => JumpTest.scale c (S g)) T = c * actual hζ a X S T := by
  have h : Spread ({()} : Finset Unit) (fun _ => c) (fun g => JumpTest.scale c (S g))
      (fun _ => S) := ⟨by simp [Comb],by simp [Comb]⟩
  simpa using h.linear hζ ha hx T

theorem actual_plus (S T U : Actual E) :
    actual hζ a X (fun g => (S g).plus (T g)) U = actual hζ a X S U + actual hζ a X T U := by
  have h : Spread (univ : Finset Bool) (fun _ => 1) (fun g => (S g).plus (T g))
      (fun b => if b then S else T) := ⟨by simp [Comb,Fintype.sum_bool],by simp [Comb,Fintype.sum_bool]⟩
  simpa [Fintype.sum_bool] using h.linear hζ ha hx U

end
end Erdos137.Price
#print axioms Erdos137.Price.actual_weighted
#print axioms Erdos137.Price.actual_plus
