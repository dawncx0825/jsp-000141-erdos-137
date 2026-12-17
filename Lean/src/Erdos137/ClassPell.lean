import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos137

/-- A square root of A*d, or successive jumps (true for the upper ray). -/
abbrev PellCert := ℕ ⊕ List (Bool × ℕ)

namespace Pell

abbrev Ray := ℕ × ℕ

def value (A d : ℕ) (u : Ray) : ℤ := (d:ℤ)*(u.2:ℤ)^2 - (A:ℤ)*(u.1:ℤ)^2

def mix (a b : ℕ) (u v : Ray) : Ray := (a*u.1+b*v.1,a*u.2+b*v.2)

def jump (u v : Ray) (s : ℕ) : Ray := (u.1+s*v.1,u.2+s*v.2)

def step (A d R : ℕ) (good : ℕ → Bool) (u v : Ray) (s : ℕ) : Bool :=
  let w := jump u v s
  decide (0 < s ∧ w.1 ≤ R) &&
    decide ((0 < value A d u ∧ 0 < value A d w ∧ value A d v < 0) ∨
            (value A d u < 0 ∧ value A d w < 0 ∧ 0 < value A d v)) &&
    (if value A d w = 1 then good w.1 else true)

def check (A d R : ℕ) (good : ℕ → Bool) (u v : Ray) : List (Bool × ℕ) → Bool
  | [] => decide (R < u.1+v.1)
  | (true,s)::tail => step A d R good v u s && check A d R good u (jump v u s) tail
  | (false,s)::tail => step A d R good u v s && check A d R good (jump u v s) v tail

private def Covered (A d R : ℕ) (good : ℕ → Bool) (u v : Ray) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → (mix a b u v).1 ≤ R →
    value A d (mix a b u v) = 1 → good (mix a b u v).1 = true

private theorem swap {A d R : ℕ} {good : ℕ → Bool} {u v : Ray}
    (h : Covered A d R good u v) : Covered A d R good v u := by
  intro a b ha hb hR he
  have e : mix a b v u = mix b a u v := by simp [mix, Nat.add_comm]
  rw [e] at hR he ⊢
  exact h b a hb ha hR he

/-- Multiply the quadratic interpolation identity by the jump length.
All coordinates are natural, and signed values are taken in ℤ. -/
theorem interpolation (A d a b s : ℕ) (u v : Ray) :
    (s:ℤ)*value A d (mix a b u v) =
      (a:ℤ)*((s:ℤ)*a-b)*value A d u + (a:ℤ)*b*value A d (jump u v s) -
      (s:ℤ)*b*((s:ℤ)*a-b)*value A d v := by
  unfold value mix jump
  dsimp only
  push_cast
  ring

private theorem interior (a b s U V W : ℤ) (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (hlt : 0 < s*a-b) (he : s = a*(s*a-b)*U + a*b*W - s*b*(s*a-b)*V)
    (sign : (0 < U ∧ 0 < W ∧ V < 0) ∨ (U < 0 ∧ W < 0 ∧ 0 < V)) : False := by
  have h₁ := mul_pos ha hlt
  have h₂ := mul_pos ha hb
  have h₃ := mul_pos (mul_pos hs hb) hlt
  rcases sign with ⟨hu,hw,hv⟩ | ⟨hu,hw,hv⟩
  · have hsq : 1 ≤ a*a := by nlinarith
    have hm := mul_le_mul_of_nonneg_left hsq hs.le
    have hU := mul_le_mul_of_nonneg_left (show 1 ≤ U by omega) h₁.le
    have hW := mul_le_mul_of_nonneg_left (show 1 ≤ W by omega) h₂.le
    have hV := mul_neg_of_pos_of_neg h₃ hv
    linarith only [hm,he,hU,hW,hV]
  · linarith only [hs,he,mul_neg_of_pos_of_neg h₁ hu, mul_neg_of_pos_of_neg h₂ hw,
      mul_pos h₃ hv]

private theorem stepSound {A d R : ℕ} {good : ℕ → Bool} {u v : Ray} {s : ℕ}
    (h : step A d R good u v s = true)
    (next : Covered A d R good (jump u v s) v) : Covered A d R good u v := by
  simp only [step, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hs,_⟩,sign⟩,checked⟩ := h
  intro a b ha hb hR he
  rcases lt_trichotomy b (s*a) with lt | eq | gt
  · have hid := interpolation A d a b s u v
    rw [he, mul_one] at hid
    exact (interior a b s _ _ _ (by exact_mod_cast ha) (by exact_mod_cast hb)
      (by exact_mod_cast hs) (sub_pos.mpr (by exact_mod_cast lt)) hid sign).elim
  · subst b
    have e : value A d (mix a (s*a) u v) = (a:ℤ)^2*value A d (jump u v s) := by
      unfold value mix jump
      dsimp only
      push_cast
      ring
    have hd : (a:ℤ) ∣ 1 := by
      rw [← he,e,pow_two,mul_assoc]
      exact dvd_mul_right _ _
    have ha1 := Nat.eq_one_of_dvd_one (show a ∣ 1 by exact_mod_cast hd)
    subst a
    have em : mix 1 (s*1) u v = jump u v s := by simp [mix,jump]
    rw [em] at he ⊢
    rwa [ite_eq_left he] at checked
  · have e : mix a b u v = mix a (b-s*a) (jump u v s) v := by
      have e' : b-s*a+s*a = b := Nat.sub_add_cancel gt.le
      unfold mix jump
      dsimp only
      congr 1 <;> nlinarith [congrArg (fun z : ℕ => z*v.1) e',
        congrArg (fun z : ℕ => z*v.2) e']
    rw [e] at hR he ⊢
    exact next a (b-s*a) ha (by omega) hR he

private theorem cover {A d R : ℕ} {good : ℕ → Bool}
    (steps : List (Bool × ℕ)) (u v : Ray) (h : check A d R good u v steps = true) :
    Covered A d R good u v := by
  induction steps generalizing u v with
  | nil =>
    simp only [check, decide_eq_true_eq] at h
    intro a b ha hb hR _
    have hl := Nat.mul_le_mul_right u.1 ha
    have hr := Nat.mul_le_mul_right v.1 hb
    change a*u.1 + b*v.1 ≤ R at hR
    simp only [Nat.one_mul] at hl hr
    omega
  | cons head tail ih =>
    obtain ⟨up,s⟩ := head
    cases up <;> rw [check, Bool.and_eq_true] at h
    · exact stepSound h.1 (ih _ _ h.2)
    · exact swap (stepSound h.1 (swap (ih _ _ h.2)))

theorem coneSound (A d R : ℕ) (good : ℕ → Bool) (steps : List (Bool × ℕ))
    (h : check A d R good (1,0) (0,1) steps = true) (x y : ℕ)
    (hx : 1 ≤ x) (hu : x ≤ R) (hpos : 0 < y) (he : d*y^2=A*x^2+1) :
    good x = true := by
  have e : mix x y (1,0) (0,1) = (x,y) := by simp [mix]
  have hv : value A d (x,y) = 1 := by
    change (d:ℤ)*(y:ℤ)^2 - (A:ℤ)*(x:ℤ)^2 = 1
    have h' : (d:ℤ)*(y:ℤ)^2 = (A:ℤ)*(x:ℤ)^2 + 1 := by exact_mod_cast he
    omega
  have hc := cover steps _ _ h x y hx hpos
  rw [e] at hc
  exact hc hu hv

theorem squareImpossible (A d h x y : ℕ) (hA : 0 < A) (hd : 0 < d) (hh : h^2 = A*d)
    (hx : 1 ≤ x) (hy : 0 < y) (he : d*y^2 = A*x^2+1) : False := by
  have hp : 0 < h := by
    by_contra! h0
    have := Nat.mul_pos hA hd
    rw [show h = 0 by omega] at hh
    norm_num at hh
    omega
  have eq : (d*y)^2 = (h*x)^2 + d := by
    calc
      _ = d*(d*y^2) := by ring
      _ = _ := by rw [he,mul_pow h x, hh]; ring
  have lt : h*x < d*y := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle 2
    omega
  have h₁ := Nat.mul_le_mul_right (d*y+h*x) (show h*x+1 ≤ d*y from lt)
  have h₂ := Nat.mul_le_mul_left d (show 1 ≤ y from hy)
  have h₃ := Nat.mul_pos hp hx
  nlinarith

end Pell

def pellCheck (A d R : ℕ) (good : ℕ → Bool) (cert : PellCert) : Bool :=
  decide (0 < A ∧ 0 < d) &&
    match cert with
    | .inl h => decide (h^2 = A*d)
    | .inr steps => Pell.check A d R good (1,0) (0,1) steps

theorem pellSound (A d R : ℕ) (good : ℕ → Bool) (cert : PellCert)
    (h : pellCheck A d R good cert = true) (x y : ℕ)
    (hx : 1 ≤ x) (hu : x ≤ R) (hpos : 0 < y) (he : d*y^2=A*x^2+1) :
    good x = true := by
  cases cert with
  | inl root =>
    simp only [pellCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    exact (Pell.squareImpossible A d root x y h.1.1 h.1.2 h.2 hx hpos he).elim
  | inr steps =>
    simp only [pellCheck, Bool.and_eq_true] at h
    exact Pell.coneSound A d R good steps h.2 x y hx hu hpos he

end Erdos137
