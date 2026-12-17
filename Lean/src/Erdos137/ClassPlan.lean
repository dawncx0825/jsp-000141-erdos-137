import Erdos137.ClassCore

namespace Erdos137

def unit6 (u : ℕ) := 3*u + (if u%2 = 0 then 1 else 2)

theorem unit6Mono : Monotone unit6 := by
  intro u v h
  unfold unit6
  split_ifs <;> omega

theorem unit6All (t : ℕ) (hc : t.Coprime 6) : unit6 (t/3) = t := by
  have h₂ : ¬ 2 ∣ t := fun h => Nat.prime_two.not_dvd_one
    (hc.gcd_eq_one ▸ Nat.dvd_gcd h (by decide : 2 ∣ 6))
  have h₃ : ¬ 3 ∣ t := fun h => Nat.prime_three.not_dvd_one
    (hc.gcd_eq_one ▸ Nat.dvd_gcd h (by decide : 3 ∣ 6))
  unfold unit6
  split <;> omega

def RowResult (N : ℕ) := 2 ≤ N → Weak (N-1) → Weak (N+1) → N = 2 ∨ N = 3

/-- Half-open range of indices into unit6, with a common inclusive x bound.
A positive P specifies an optional prime-cube splitting point. -/
structure Tile where
  lo : ℕ
  hi : ℕ
  R : ℕ
  P : ℕ

def Tile.Done (c mask : ℕ) (b : Tile) : Prop :=
  ∀ u x : ℕ, b.lo ≤ u → u < b.hi → 1 ≤ x → x ≤ b.R →
    mask.testBit (x%6) = true → RowResult (c*(unit6 u)^3*x^2)

def Tile.valid (c h : ℕ) (b : Tile) : Bool :=
  let t := unit6 b.lo
  let N := c*t^3*(b.R+1)^2
  decide ((b.lo = 0 ∧ b.hi = 1 ∧ c = 1) ∨ (2^44 < N ∧ 2^h < (N^2*t^3)^5))

theorem Tile.bound (c i j : ℕ) (b : Tile) (hb : b.valid c (cap i j) = true)
    (u x : ℕ) (hl : b.lo ≤ u) (hu : u < b.hi) (hc : c*(unit6 u)^3 ≠ 1)
    (hw : rowBudget i j (unit6 u) (c*(unit6 u)^3*x^2)) : x ≤ b.R := by
  simp only [valid, decide_eq_true_eq] at hb
  rcases hb with ⟨h₁,h₂,rfl⟩ | ⟨h₁,h₂⟩
  · exact (hc (by rw [show u = 0 by omega]; decide)).elim
  by_contra! h
  have ht := Nat.pow_le_pow_left (unit6Mono hl) 3
  have hh := Nat.mul_le_mul (Nat.mul_le_mul_left c ht) (Nat.pow_le_pow_left h 2)
  rcases hw with hw|hw
  · exact (not_le_of_gt h₁) (hh.trans hw)
  · exact (not_le_of_gt h₂)
      ((Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.pow_le_pow_left hh 2) ht) 5).trans hw)

def tilesOK (c h : ℕ) : ℕ → List Tile → Bool
  | lo, [] => decide (10923 ≤ lo)
  | lo, b::bs => (b.lo == lo) && b.valid c h && tilesOK c h b.hi bs

theorem tilesCover (c h u : ℕ) (hu : u < 10923) (bs : List Tile) (lo : ℕ) (hl : lo ≤ u)
    (hv : tilesOK c h lo bs = true) :
    ∃ b ∈ bs, b.lo ≤ u ∧ u < b.hi ∧ b.valid c h = true := by
  induction bs generalizing lo with
  | nil => simp [tilesOK] at hv; omega
  | cons b bs ih =>
    simp only [tilesOK, Bool.and_eq_true, beq_iff_eq] at hv
    by_cases h' : u < b.hi
    · exact ⟨b,List.mem_cons_self,by omega,h',hv.1.2⟩
    obtain ⟨a,ha,hh⟩ := ih b.hi (by omega) hv.2
    exact ⟨a,List.mem_cons_of_mem _ ha,hh⟩

structure Plan where
  i : ℕ
  j : ℕ
  e : ℕ
  mask : ℕ
  tiles : List Tile

def Plan.c (p : Plan) := rowFactor p.i p.j p.e 1
def Plan.ok (p : Plan) := tilesOK p.c (cap p.i p.j) 0 p.tiles
def Plan.Done (p : Plan) := ∀ b ∈ p.tiles, b.Done p.c p.mask

def Plan.hit (i j e r : ℕ) (p : Plan) : Bool :=
  p.i == i && p.j == j && p.e == e && p.mask.testBit r

def maskOK (ps : List Plan) :=
  ∀ i j : Fin 3, ∀ e : Fin 7, ∀ r : Fin 6, e.val ∣ 6 →
    ((i.val = 2 ↔ 2 ∣ e.val ∨ 2 ∣ r.val) ∧ (j.val = 2 ↔ 3 ∣ e.val ∨ 3 ∣ r.val)) →
    ps.any (Plan.hit i j e r) = true

theorem plansCover (ps : List Plan) (hm : maskOK ps) (hv : ps.all Plan.ok = true)
    (hd : ∀ p ∈ ps, p.Done) : CoreRows := by
  intro i j e t hi hj he _ ht hc A ha x hx hr N
  dsimp only [N,A] at *
  intro hn hw
  have he' := Nat.le_of_dvd (by decide : 0 < 6) he
  have hm' := hm ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨e,by omega⟩ ⟨x%6,by omega⟩ he
  simp only at hm'
  unfold rowMask at hr
  obtain ⟨p,hp,h⟩ := List.any_eq_true.mp (hm' (by omega))
  simp only [Plan.hit, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,hmx⟩ := h
  have h₁ := List.all_eq_true.mp hv p hp
  obtain ⟨b,hb,hl,hu,hv⟩ := tilesCover p.c (cap p.i p.j) (t/3) (by omega)
    p.tiles 0 (Nat.zero_le _) h₁
  have heq : p.c*(unit6 (t/3))^3 = rowFactor p.i p.j p.e t := by
    rw [unit6All t hc]
    simp [Plan.c,rowFactor,mul_pow,mul_assoc]
  have hR := b.bound p.c p.i p.j hv (t/3) x hl hu (by rwa [heq])
    (by rw [heq,unit6All t hc]; exact hw)
  have hf := hd p hp b hb (t/3) x hl hu hx hR hmx
  rw [heq] at hf
  exact hf hn

end Erdos137
#print axioms Erdos137.plansCover
