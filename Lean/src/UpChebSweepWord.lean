import UpChebEdgePaired
import UpChebPolarProgram

namespace Erdos137.Calibration.Edge.Half
open NumberField Finset Erdos137.Scalar.Frame Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone WindowPrice Profile
open scoped Classical BigOperators
noncomputable section
set_option quotPrecheck false
variable {K X Y Λ σ : Type} [Field K] [NumberField K] {n b G : ℕ}
    (p : Fin G) (t : Fin (n+n))
local notation "Rows" => OtherWords (m:=fun _ : Fin G => n+n) p t

def width (n : ℕ) (q : Fin G) : ℕ := if q = p then n else n+n

theorem width_here : width p n p = n := ite_eq_left rfl
theorem width_off (q : Fin G) (h : q ≠ p) : width p n q = n+n := ite_eq_right h
theorem width_le (q : Fin G) : width p n q ≤ n+n := by
  unfold width
  split <;> omega

def restore (z : Word (width p n)) : Rows :=
  ⟨fun q => if h : q = p then t else (z q).cast (width_off p q h), by simp⟩

theorem restore_off (z : Word (width p n)) (q : Fin G) (h : q ≠ p) :
    (restore p t z).val q = (z q).cast (width_off p q h) := dite_eq_right h

def insert (g : Rows) (i : Fin n) : Word (width p n) :=
  fun q => if h : q = p then i.rev.cast (by rw [h,width_here])
    else (g.val q).cast (width_off p q h).symm

theorem insert_here (g : Rows) (i : Fin n) :
    insert p t g i p = i.rev.cast (width_here p).symm := by simp [insert]

theorem insert_off (g : Rows) (i : Fin n) (q : Fin G) (h : q ≠ p) :
    insert p t g i q = (g.val q).cast (width_off p q h).symm := dite_eq_right h

/-- The current coordinate is reversed. All other indices keep their original order. -/
def lanes : Rows × Fin n ≃ Word (width p n) where
  toFun a := insert p t a.1 a.2
  invFun z := (restore p t z, ((z p).cast (width_here p)).rev)
  left_inv := by
    rintro ⟨g,i⟩
    refine Prod.ext (Subtype.ext (funext fun q => ?_)) ?_
    · by_cases h : q = p
      · subst q; exact (restore p t _).property.trans g.property.symm
      dsimp only
      rw [restore_off p t _ q h,insert_off p t _ _ q h]
      rfl
    · simp [insert_here]
  right_inv := by
    intro z
    funext q
    by_cases h : q = p
    · subst q; simp [insert_here]
    dsimp only
    rw [insert_off p t _ _ q h,restore_off p t _ q h]
    rfl

theorem anti (g : Rows) : StrictAnti fun i => lanes p t (g,i) := by
  intro i j hij
  have hj : j.rev < i.rev := by simpa using hij
  change insert p t g j < insert p t g i
  refine lt_of_le_not_ge (fun q => ?_) (fun h => ?_)
  · by_cases h : q = p
    · subst q; rw [insert_here,insert_here]; exact hj.le
    rw [insert_off p t _ _ q h,insert_off p t _ _ q h]
  · have hh := h p
    rw [insert_here,insert_here] at hh
    exact hj.not_ge hh

theorem restore_lanes (g : Rows) (i : Fin n) :
    restore p t (lanes p t (g,i)) = g :=
  congrArg Prod.fst ((lanes p t).symm_apply_apply (g,i))

variable (x : State K σ G (n+n))

def factors (q : Fin G) : Factor K (width p n q) :=
  if h : q = p then 1 else
  (x.mat q).submatrix (Fin.cast (width_off p q h)) (Fin.cast (width_off p q h))

omit [NumberField K] in
theorem factors_here : factors p x p = 1 := dite_eq_left rfl

omit [NumberField K] in
theorem factors_off (q : Fin G) (h : q ≠ p) :
    factors p x q = (x.mat q).submatrix (Fin.cast (width_off p q h)) (Fin.cast (width_off p q h)) :=
  dite_eq_right h

theorem factor_eq (g a : Rows) (i j : Fin n) :
    (∏ q, factors p x q (lanes p t (g,i) q) (lanes p t (a,j) q)) =
      halfCoeffs p t x.mat g (basis i) (a,j) := by
  rw [← mul_prod_erase _ _ (mem_univ p)]
  change _ * _ = basis (K:=K) i j * ∏ q ∈ univ.erase p, x.mat q (g.val q) (a.val q)
  congr 1
  · change factors p x p (insert p t g i p) (insert p t a j p) = _
    rw [factors_here,insert_here,insert_here]
    simp [Matrix.one_apply,basis,Pi.single_apply,eq_comm]
  · apply prod_congr rfl
    intro q hq
    have h := (mem_erase.mp hq).1
    change factors p x q (insert p t g i q) (insert p t a j q) = _
    rw [factors_off p x q h,insert_off p t _ _ q h,insert_off p t _ _ q h]
    rfl

end
end Erdos137.Calibration.Edge.Half
#print axioms Erdos137.Calibration.Edge.Half.anti
#print axioms Erdos137.Calibration.Edge.Half.factor_eq
