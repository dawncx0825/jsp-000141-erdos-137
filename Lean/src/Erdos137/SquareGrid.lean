import Erdos137.AnchorGrid
import Erdos137.Rough

namespace Erdos137

def singleReject (n p : ℕ) :=
  windowPrime p && decide (5 ≤ p) && (n%p == 0) && !(n%(p*p) == 0)

theorem singleBad (n p : ℕ) (hw : Weak n) (h : singleReject n p = true) : False := by
  simp only [singleReject, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    beq_iff_eq, beq_eq_false_iff_ne] at h
  obtain ⟨⟨⟨hp,h5⟩,hd⟩,hs⟩ := h
  have he := hw p (windowPrime_sound hp) h5 (Nat.dvd_of_mod_eq_zero hd)
  rw [pow_two] at he
  exact hs (Nat.mod_eq_zero_of_dvd he)

def roughTest (n u B r s : ℕ) : Bool :=
  decide (4 ≤ B) && (n%u == 0) && (u.gcd (n/u) == 1) && (u.gcd (Nat.factorial B) == 1) &&
    decide (u < B^5 ∧ (r^2 < u ∧ u < (r+1)^2) ∧ (s^3 < u ∧ u < (s+1)^3))

theorem roughBad (n u B r s : ℕ) (hw : Weak n) (h : roughTest n u B r s = true) :
    False := by
  simp only [roughTest, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hb,hd⟩,hc⟩,hg⟩,hu,hr,hs⟩ := h
  exact roughReject n u B r s hw (Nat.dvd_of_mod_eq_zero hd) hc hb hg hu hr hs

def sqStep (x z : ℕ) : ℕ :=
  if x ≤ 2^34 ∧ x ≠ 7 then
    if z%4 = 0 then
      if singleReject (x+1) (z/4%512) then z/2048 else 0
    else if z%4 = 1 then
      if singleReject (x^2+1) (z/4%262144) then z/1048576 else 0
    else if z%4 = 2 then
      if roughTest (x+1) (z/4%2^34) 112 (z/2^36%2^17) (z/2^53%2^12) then z/2^65 else 0
    else
      if roughTest (x^2+1) (z/4%2^69) 16384 (z/2^71%2^35) (z/2^106%2^24) then z/2^130 else 0
  else z

def sqWalk (d l r s t z : ℕ) :=
  walk (fun c => walk (fun b => sqStep (d*b^2*c^3+1)) l (r-l)) s (t-s) z

def SquareBox (d l r s t : ℕ) : Prop :=
  ∀ b c, l ≤ b → b < r → s ≤ c → c < t →
    let x := d*b^2*c^3+1
    x ≤ 2^34 → Weak (x+1) → Weak (x^2+1) → x = 7

theorem sqZero (x : ℕ) : sqStep x 0 = 0 := by
  unfold sqStep
  split
  · rw [ite_eq_left (by decide : (0:ℕ)%4 = 0)]
    split <;> rfl
  · rfl

theorem sqStep_sound (x z : ℕ) (h : sqStep x z ≠ 0) (hx : x ≤ 2^34)
    (h1 : Weak (x+1)) (h2 : Weak (x^2+1)) : x = 7 := by
  by_contra hn
  rw [sqStep, ite_eq_left ⟨hx,hn⟩] at h
  split at h
  · split at h
    · exact singleBad _ _ h1 (by assumption)
    · contradiction
  split at h
  · split at h
    · exact singleBad _ _ h2 (by assumption)
    · contradiction
  split at h
  · split at h
    · exact roughBad _ _ _ _ _ h1 (by assumption)
    · contradiction
  split at h
  · exact roughBad _ _ _ _ _ h2 (by assumption)
  · contradiction

theorem sqSound {d l r s t z : ℕ} (h : sqWalk d l r s t z ≠ 0) : SquareBox d l r s t := by
  intro b c hbl hbr hcs hct
  let f := fun c b => sqStep (d*b^2*c^3+1)
  have hz (c : ℕ) : walk (f c) l (r-l) 0 = 0 := by
    by_contra hn
    exact (walkSound (f c) (fun _ => sqZero _) l (r-l) 0 hn).1 rfl
  obtain ⟨w,hw⟩ := (walkSound _ hz s (t-s) z h).2 c hcs (by omega)
  obtain ⟨v,hv⟩ := (walkSound (f c) (fun _ => sqZero _) l (r-l) w hw).2 b hbl (by omega)
  exact sqStep_sound _ v hv

theorem sqAbove {d l r s t : ℕ} (h : 2^34 ≤ d*l^2*s^3) : SquareBox d l r s t := by
  intro b c hb _ hc _ x hx
  have he := h.trans (Nat.mul_le_mul (Nat.mul_le_mul_left d (Nat.pow_le_pow_left hb 2))
    (Nat.pow_le_pow_left hc 3))
  unfold x at hx
  omega

theorem sqB {d l m r s t : ℕ} (h : SquareBox d l m s t) (h' : SquareBox d m r s t) :
    SquareBox d l r s t := by
  intro b c hl hr hs ht
  by_cases hh : b < m
  · exact h b c hl hh hs ht
  · exact h' b c (by omega) hr hs ht

theorem sqC {d l r s m t : ℕ} (h : SquareBox d l r s m) (h' : SquareBox d l r m t) :
    SquareBox d l r s t := by
  intro b c hl hr hs ht
  by_cases hh : c < m
  · exact h b c hl hr hs hh
  · exact h' b c hl hr (by omega) ht

theorem squareConclusion (h1 : SquareBox 1 1 131073 1 2581) (h2 : SquareBox 2 1 131073 1 2581)
    (h3 : SquareBox 3 1 131073 1 2581) (h6 : SquareBox 6 1 131073 1 2581)
    (a x : ℕ) (ha : 1 ≤ a) (h : Restricted a) (he : a+1 = x^2) (hb : a+1 ≤ 2^68) : a = 48 := by
  have hx : 1 < x := by
    by_contra! hn
    have := Nat.pow_le_pow_left hn 2
    omega
  have hxu : x ≤ 2^34 := by
    by_contra! hn
    have := Nat.pow_le_pow_left (show 2^34+1 ≤ x by omega) 2
    omega
  obtain ⟨hm,hp,hpp⟩ := squareNeighbours a x ha h he
  obtain ⟨d,b,c,hd,hbl,hcl,heq⟩ := weakParam (x-1) (by omega) hm
  have hdp : 1 ≤ d := Nat.pos_of_dvd_of_pos hd (by decide)
  have hdr := Nat.le_of_dvd (by decide : 0 < 6) hd
  have hg : SquareBox d 1 131073 1 2581 := by
    interval_cases d <;> first | assumption | exact (show ¬ 4 ∣ 6 by decide) hd |>.elim | exact (show ¬ 5 ∣ 6 by decide) hd |>.elim
  have hbr : b < 131073 := by
    by_contra! hn
    have := Nat.mul_le_mul (Nat.mul_le_mul hdp (Nat.pow_le_pow_left hn 2))
      (Nat.pow_le_pow_left hcl 3)
    norm_num at this
    omega
  have hcr : c < 2581 := by
    by_contra! hn
    have := Nat.mul_le_mul (Nat.mul_le_mul hdp (Nat.pow_le_pow_left hbl 2))
      (Nat.pow_le_pow_left hn 3)
    norm_num at this
    omega
  have ht := hg b c hbl hbr hcl hcr
  rw [show d*b^2*c^3+1 = x by omega] at ht
  have h7 := ht hxu hp hpp
  rw [h7] at he
  omega

end Erdos137
