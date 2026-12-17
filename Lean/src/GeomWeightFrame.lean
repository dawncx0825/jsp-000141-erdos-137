import GeomPrelude

/- The frequency of the first occupied slot is the actual first
   nominal root. The empty prelude has this same frequency. Later
   endpoints are fixed by the original geometric progression. Every
   translated score is encoded in the vertical gap, so even negative
   bounded corrections leave the horizontal bands unchanged. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Prelude
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice Finset Filter
open scoped Classical
variable {K X J D : Type} [Field K] {A : Env X} {N : ℕ} (P : Mux K A J D N)

def root (T : ℝ) (i : D) := baseScore P 1 T 0 i 0 / (T^2-P.start i*T)
def freq (T : ℝ) (i : D) : ℕ → ℝ
  | 0 => root P T i
  | 1 => root P T i
  | j+2 => (bandAt (P.base i) (j+1)).lo

def top (T : ℝ) (i : D) : ℕ → ℝ
  | 0 => T^2
  | j+1 => (P.start i + 1 - j)*T

def step (T : ℝ) (i : D) (j : ℕ) := top P T i j - top P T i (j+1)

theorem step_first (T : ℝ) (i : D) :
    step P T i 0 = T^2 - (P.start i + 1)*T := by simp [step,top]

theorem step_succ (T : ℝ) (i : D) (j : ℕ) :
    step P T i (j+1) = T := by simp [step,top]; ring

theorem basic (T : ℝ) (i : D) (j : Fin N) :
    increment (baseScore P 1 T 0 i) j.succ =
      T * (bandAt (P.base i) (j.val+1)).lo := by
  rw [increment,Fin.cases_succ,baseScore,baseScore]
  simp only [Mux.coeffScore,Fin.val_succ,Fin.val_castSucc,Pi.zero_apply,one_mul,add_zero]
  change _ + rate (P.base i) (j.val+1)*T - (_ + rate (P.base i) j.val*T) = _
  rw [rate_succ,lo_succ]
  ring

theorem start_pos (i : D) : 0 < P.start i :=
  lt_of_le_of_lt (Nat.cast_nonneg _) (P.start_gt i)

theorem nominal (T : ℝ) (i : D) (hT : P.start i + 1 < T) (j : Fin (N+2)) :
    (route P).weight T i j = step P T i j.val * freq P T i j.val := by
  have h₀ := start_pos P i
  have hp : 0 < T := by linarith
  cases j using Fin.cases with
  | zero =>
    rw [start_edge,Fin.val_zero,step_first,freq,initial,root]
    exact (prefix_ratio hT _).resolve_right hp.ne'
  | succ j =>
    cases j using Fin.cases with
    | zero =>
      rw [(next_edge P T i).resolve_right (by linarith),Fin.val_succ,Fin.val_zero,step_succ,
        freq,root,show T^2-P.start i*T = (T-P.start i)*T by ring]
      field_simp
    | succ j => rw [later,Fin.val_succ,Fin.val_succ,step_succ,freq,basic]

def split (t : ℝ) (x : Fin (N+1) → ℝ) := prepend (t*x 0) x

theorem split_inc (t : ℝ) (x y : Fin (N+1) → ℝ) (j : Fin (N+2)) :
    increment (split t (x+y)) j = increment (split t x) j + increment (split t y) j := by
  have he : split t (x+y) = split t x + split t y := by
    ext k
    cases k using Fin.cases <;> simp [split,prepend,mul_add]
  rw [he]
  cases j using Fin.cases <;> simp [increment]
  ring

def inc (T : ℝ) (i : D) (γ : Fin (N+1) → ℝ) (j : ℕ) :=
  if h : j < N+2 then increment (split (portion T (P.start i)) γ) ⟨j,h⟩ else 0

def gap (T : ℝ) (i : D) (γ : Fin (N+1) → ℝ) (j : ℕ) :=
  step P T i j + inc P T i γ j / freq P T i j

theorem translated (T : ℝ) (i : D) (hT : P.start i + 1 < T)
    (γ : Fin (N+1) → ℝ) (j : Fin (N+2)) (hl : 0 < freq P T i j.val) :
    gap P T i γ j.val * freq P T i j.val =
      increment (split (portion T (P.start i))
        (fun k => P.floorScore 1 T i + (P.coeffScore 1 T i k + γ k))) j := by
  have he : (fun k => P.floorScore 1 T i + (P.coeffScore 1 T i k + γ k)) =
      baseScore P 1 T 0 i + γ := by
    ext k
    simp [baseScore,add_assoc]
  rw [he,split_inc,gap,add_mul,div_mul_cancel₀ _ hl.ne',← nominal P T i hT j,
    inc,dite_eq_left j.isLt]
  rfl

theorem root_formula (T : ℝ) (i : D) (hT : P.start i + 1 < T) :
    root P T i = (P.base i).lo +
      (rate (P.base i) 0 + P.start i * (P.base i).lo)/(T-P.start i) := by
  have h₀ := start_pos P i
  have hp : 0 < T := by linarith
  have hd : 0 < T-P.start i := by linarith
  unfold root baseScore Mux.floorScore Mux.height Mux.coeffScore
  simp only [one_mul,Pi.zero_apply,add_zero,Fin.val_zero]
  rw [show T^2-P.start i*T = (T-P.start i)*T by ring]
  unfold rate
  field_simp
  ring

theorem root_inside (i : D) :
    ∀ᶠ T : ℝ in atTop, (P.base i).lo ≤ root P T i ∧ root P T i < (P.base i).hi := by
  let C := rate (P.base i) 0 + P.start i * (P.base i).lo
  have hc := add_nonneg (rate_pos (P.base i) 0).le
    (mul_nonneg (start_pos P i).le (P.base i).pos.le)
  have h := (P.base i).lt
  filter_upwards [eventually_gt_atTop (P.start i + 1),
    eventually_gt_atTop (C / ((P.base i).hi - (P.base i).lo) + P.start i)] with T hT ht
  rw [root_formula P T i hT]
  have hd : 0 < T-P.start i := by linarith
  refine ⟨le_add_of_nonneg_right (div_nonneg hc hd.le),?_⟩
  have hw := (div_lt_iff₀ (sub_pos.mpr h)).mp ((lt_sub_iff_add_lt).mpr ht)
  apply lt_sub_iff_add_lt'.mp
  apply (div_lt_iff₀ hd).mpr
  rw [mul_comm (_-_ : ℝ) (T-P.start i)]
  exact hw

theorem mono (T : ℝ) (i : D) (hr : root P T i ≤ (P.base i).hi) :
    Monotone (freq P T i) := by
  apply monotone_nat_of_le_succ
  rintro (_|(_|j))
  · exact le_rfl
  · simpa only [freq,lo_succ,bandAt_zero] using hr
  exact lo_mono _ (Nat.le_succ _)

end Erdos137.Relative.Multiplex.Prelude
#print axioms Erdos137.Relative.Multiplex.Prelude.translated
#print axioms Erdos137.Relative.Multiplex.Prelude.root_inside
