import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-!
# A six-player harmonic game with polynomial last-iterate convergence

Binary strategies are signed means. A scalar d encodes the payoff vector
(-d,d), and scores use the same convention. Each plane groups two players.
The index n counts completed updates, starting from zero scores.
-/

noncomputable section

namespace HarmonicRates

abbrev Plane := ℝ × ℝ
abbrev Profile := Plane × Plane × Plane

def inside (x : ℝ) := -1 ≤ x ∧ x ≤ 1
def box (a : Plane) := inside a.1 ∧ inside a.2
def feasible (p : Profile) := box p.1 ∧ box p.2.1 ∧ box p.2.2
def diag (a : Plane) : Profile := (a, a, a)
def dot (a b : Plane) := a.1 * b.1 + a.2 * b.2
def S (a : Plane) := a.1 ^ 2 + a.2 ^ 2
def turn (a : Plane) (d : ℝ) : Plane := (-a.2 * d, a.1 * d)

def field (p : Profile) : Profile :=
  (turn p.1 (dot p.2.1 p.2.2), turn p.2.1 (dot p.2.2 p.1), turn p.2.2 (dot p.1 p.2.1))

-- The two summands are payoff losses against pure deviations to +1 and -1.
def losses (x d : ℝ) := (x * d - d) + (x * d - (-d))
def blockLoss (a f : Plane) := losses a.1 f.1 + losses a.2 f.2

theorem harmonic (p : Profile) :
    blockLoss p.1 (field p).1 + blockLoss p.2.1 (field p).2.1 +
    blockLoss p.2.2 (field p).2.2 = 0 := by
  simp only [blockLoss, losses, field, turn]
  ring

def stable (x d : ℝ) := ∀ u : ℝ, inside u → u * d ≤ x * d
def blockBR (a f : Plane) := stable a.1 f.1 ∧ stable a.2 f.2
def Nash (p : Profile) := feasible p ∧ blockBR p.1 (field p).1 ∧
    blockBR p.2.1 (field p).2.1 ∧ blockBR p.2.2 (field p).2.2

lemma stable_zero (x : ℝ) : stable x 0 := by
  intro u _
  simp

lemma block_iff (a : Plane) (d : ℝ) :
    blockBR a (turn a d) ↔ a = 0 ∨ d = 0 := by
  constructor
  · rintro ⟨h, g⟩
    change stable a.1 (-a.2 * d) at h
    change stable a.2 (a.1 * d) at g
    have h0 := h 0 (by norm_num [inside])
    have g0 := g 0 (by norm_num [inside])
    have hx : a.1 * d = 0 := by
      linarith [g 1 (by norm_num [inside]), g (-1) (by norm_num [inside])]
    have hy : a.2 * d = 0 := by
      linarith [h 1 (by norm_num [inside]), h (-1) (by norm_num [inside])]
    by_cases hd : d = 0
    · exact Or.inr hd
    · exact Or.inl (Prod.ext ((mul_eq_zero.mp hx).resolve_right hd)
        ((mul_eq_zero.mp hy).resolve_right hd))
  · rintro (rfl | rfl) <;> simp [blockBR, turn, stable_zero]

lemma S_nonneg (a : Plane) : 0 ≤ S a := add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma S_zero {a : Plane} (h : S a = 0) : a = 0 := by
  unfold S at h
  have hx : a.1 ^ 2 = 0 := by nlinarith [sq_nonneg a.2]
  have hy : a.2 ^ 2 = 0 := by nlinarith [sq_nonneg a.1]
  exact Prod.ext (sq_eq_zero_iff.mp hx) (sq_eq_zero_iff.mp hy)

-- The 3 x 3 Gram determinant of three planar vectors vanishes.
lemma gram (a b c : Plane) :
    S a * S b * S c = S a * dot b c ^ 2 + S b * dot c a ^ 2 +
      S c * dot a b ^ 2 - 2 * dot a b * dot b c * dot c a := by
  unfold S dot
  ring

theorem nash_iff (a b c : Plane) :
    Nash (a,b,c) ↔ feasible (a,b,c) ∧ (a = 0 ∨ b = 0 ∨ c = 0) := by
  simp only [Nash, field, block_iff]
  constructor
  · rintro ⟨hp, ha, hb, hc⟩
    refine ⟨hp, ?_⟩
    rcases ha with ha | ha
    · exact Or.inl ha
    rcases hb with hb | hb
    · exact Or.inr (Or.inl hb)
    rcases hc with hc | hc
    · exact Or.inr (Or.inr hc)
    have hz := gram a b c
    simp only [ha, hb, hc, zero_pow (by decide : 2 ≠ 0), mul_zero,
      add_zero, sub_zero, mul_eq_zero] at hz
    rcases hz with (h | h) | h
    · exact Or.inl (S_zero h)
    · exact Or.inr (Or.inl (S_zero h))
    · exact Or.inr (Or.inr (S_zero h))
  · rintro ⟨hp, h⟩
    refine ⟨hp, ?_⟩
    rcases h with rfl | rfl | rfl <;> simp [dot]

def distSq (p q : Profile) :=
  S (p.1 - q.1) + S (p.2.1 - q.2.1) + S (p.2.2 - q.2.2)

def nearest (p : Profile) (r : ℝ) :=
  (∀ q : Profile, Nash q → r ≤ distSq p q) ∧ ∃ q : Profile, Nash q ∧ distSq p q = r

theorem exact_distance (a : Plane) (ha : box a) : nearest (diag a) (S a) := by
  constructor
  · rintro ⟨b,c,d⟩ hq
    rcases ((nash_iff b c d).mp hq).2 with h | h | h <;>
      simp only [distSq, diag, h, sub_zero] <;>
      linarith [S_nonneg (a - b), S_nonneg (a - c), S_nonneg (a - d)]
  · refine ⟨(0,a,a), (nash_iff 0 a a).mpr ⟨⟨?_,ha,ha⟩,Or.inl rfl⟩, ?_⟩
    · norm_num [box, inside]
    · simp [distSq, diag, S]

-- A product of three bounded coordinates changes by at most 3D.
lemma triple_bound {x y z u v w D : ℝ}
    (hy : |y| ≤ 1) (hz : |z| ≤ 1) (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (hx : |x-u| ≤ D) (hy' : |y-v| ≤ D) (hz' : |z-w| ≤ D) :
    |x*y*z - u*v*w| ≤ 3*D := by
  have hD := (abs_nonneg _).trans hx
  rw [show x*y*z - u*v*w = (x-u)*y*z + u*(y-v)*z + u*v*(z-w) by ring]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  simp only [abs_mul]
  calc
    _ ≤ D*1*1 + 1*D*1 + 1*1*D := by gcongr
    _ = 3*D := by ring

def near (D : ℝ) (a b : Plane) := |a.1 - b.1| ≤ D ∧ |a.2 - b.2| ≤ D
def allNear (D : ℝ) (p q : Profile) :=
  near D p.1 q.1 ∧ near D p.2.1 q.2.1 ∧ near D p.2.2 q.2.2

lemma abs_inside {x : ℝ} (hx : inside x) : |x| ≤ 1 := abs_le.mpr hx

lemma dot_bound {x u D : ℝ} {b c v : Plane} (w : Plane)
    (hu : inside u) (hb : box b) (hc : box c) (hv : box v)
    (hx : |x-u| ≤ D) (hb' : near D b v) (hc' : near D c w) :
    |x * dot b c - u * dot v w| ≤ 6 * D := by
  rw [show x * dot b c - u * dot v w =
    (x*b.1*c.1 - u*v.1*w.1) + (x*b.2*c.2 - u*v.2*w.2) by unfold dot; ring]
  apply (abs_add_le _ _).trans
  have e := triple_bound (abs_inside hb.1) (abs_inside hc.1) (abs_inside hu)
    (abs_inside hv.1) hx hb'.1 hc'.1
  have f := triple_bound (abs_inside hb.2) (abs_inside hc.2) (abs_inside hu)
    (abs_inside hv.2) hx hb'.2 hc'.2
  linarith

lemma turn_bound {a b c u v w : Plane} {D : ℝ}
    (hu : box u) (hb : box b) (hc : box c) (hv : box v)
    (ha' : near D a u) (hb' : near D b v) (hc' : near D c w) :
    near (6 * D) (turn a (dot b c)) (turn u (dot v w)) := by
  constructor
  · simp only [turn, neg_mul, neg_sub_neg]
    rw [abs_sub_comm]
    exact dot_bound w hu.2 hb hc hv ha'.2 hb' hc'
  · exact dot_bound w hu.1 hb hc hv ha'.1 hb' hc'

theorem lipschitz {p q : Profile} {D : ℝ} (hp : feasible p) (hq : feasible q)
    (hn : allNear D p q) : allNear (6*D) (field p) (field q) :=
  ⟨turn_bound hq.1 hp.2.1 hp.2.2 hq.2.1 hn.1 hn.2.1 hn.2.2,
   turn_bound hq.2.1 hp.2.2 hp.1 hq.2.2 hn.2.1 hn.2.2 hn.1,
   turn_bound hq.2.2 hp.1 hp.2.1 hq.1 hn.2.2 hn.1 hn.2.1⟩

def η : ℝ := 1/128

theorem stepsize : 0 < η ∧ η ≤ (2 * 1) / (2 * (6 + 2) * (2 * 6)) := by
  norm_num [η]

def reg (b x : ℝ) := (x - b)^2 / 2

theorem convexity (b x u t : ℝ) :
    reg b (t*x + (1-t)*u) =
      t * reg b x + (1-t) * reg b u - 1/2 * t * (1-t) * (x-u)^2 := by
  unfold reg
  ring

def chooses (b q x : ℝ) := inside x ∧ ∀ u : ℝ, inside u → q*u - reg b u ≤ q*x - reg b x
def pairChoice (b q a : Plane) := chooses b.1 q.1 a.1 ∧ chooses b.2 q.2 a.2
def start : Plane := (1/2,0)
def choice (q p : Profile) := pairChoice start q.1 p.1 ∧
    pairChoice start q.2.1 p.2.1 ∧ pairChoice start q.2.2 p.2.2

lemma optimal {x : ℝ} (b : ℝ) (hx : inside x) : chooses b (x-b) x := by
  refine ⟨hx, fun u _ => ?_⟩
  unfold reg
  nlinarith [sq_nonneg (u-x)]

lemma diagChoice {a : Plane} (ha : box a) : choice (diag (a-start)) (diag a) := by
  have h : pairChoice start (a-start) a := ⟨optimal _ ha.1, optimal _ ha.2⟩
  exact ⟨h,h,h⟩

def addStep (q v : Plane) : Plane := (q.1 + η * v.1, q.2 + η * v.2)
def advance (q v : Profile) : Profile :=
  (addStep q.1 v.1, addStep q.2.1 v.2.1, addStep q.2.2 v.2.2)

def lead (a : Plane) := addStep a (turn a (S a))
def step (a : Plane) := addStep a (turn (lead a) (S (lead a)))

def orbit : ℕ → Plane
  | 0 => start
  | n+1 => step (orbit n)

def base (n : ℕ) := diag (orbit n)
def front (n : ℕ) := diag (lead (orbit n))
def score (n : ℕ) := diag (orbit n - start)
def mid (n : ℕ) := diag (lead (orbit n) - start)

-- The update starts from q, even when the payoff is evaluated at the leading profile.
def ExtraStep (q qh p ph : ℕ → Profile) :=
  q 0 = 0 ∧ ∀ n, choice (q n) (p n) ∧ qh n = advance (q n) (field (p n)) ∧
    choice (qh n) (ph n) ∧ q (n+1) = advance (q n) (field (ph n))

lemma diag_advance (a b : Plane) :
    advance (diag (a-start)) (field (diag b)) =
    diag (addStep a (turn b (S b)) - start) := by
  suffices h : addStep (a-start) (turn b (dot b b)) = addStep a (turn b (S b)) - start by
    exact congrArg diag h
  apply Prod.ext <;> simp [addStep, turn, S, dot] <;> ring

def T (a : Plane) := (η * S a)^2
def factor (t : ℝ) := 1 - t + t^2 + 3*t^3 + t^4

lemma lead_sq (a : Plane) : S (lead a) = S a * (1 + T a) := by
  simp only [lead, addStep, turn, T, S]
  ring

lemma rot_scale (a : Plane) (u v : ℝ) :
    S (a.1*u - a.2*v, a.2*u + a.1*v) = S a * (u^2 + v^2) := by
  unfold S
  ring

theorem recurrence (a : Plane) : S (step a) = S a * factor (T a) := by
  let u := 1 - T a * (1 + T a)
  let v := η * S a * (1 + T a)
  have he : step a = (a.1*u - a.2*v, a.2*u + a.1*v) := by
    unfold step
    rw [lead_sq]
    simp only [addStep, turn, lead, u, v, T, Prod.mk.injEq]
    constructor <;> ring
  rw [he, rot_scale]
  unfold u v factor T
  ring

lemma factor_range {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1/16) :
    1-t ≤ factor t ∧ factor t ≤ 1-t/2 := by
  have h2 : t^2 ≤ t/16 := by nlinarith
  have h3 : t^3 ≤ t^2/16 := by nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg t)]
  have h4 : t^4 ≤ t^3/16 := by nlinarith [mul_le_mul_of_nonneg_left h1 (pow_nonneg h0 3)]
  unfold factor
  constructor
  · linarith [pow_nonneg h0 2, pow_nonneg h0 3, pow_nonneg h0 4]
  · linarith

lemma potential_step {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1/16) :
    1 ≤ factor t ^ 2 * (1 + 8*t) ∧ factor t ^ 2 * (1 + t/2) ≤ 1 := by
  obtain ⟨hl,hu⟩ := factor_range h0 h1
  have hp : 0 ≤ factor t := by linarith
  have hl' : 1-2*t ≤ factor t ^ 2 := by nlinarith [sq_nonneg (factor t - 1)]
  have hu' : factor t ^ 2 ≤ 1-t/2 := by nlinarith
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hl' (by positivity : 0 ≤ 1+8*t))
    nlinarith
  · refine le_trans (mul_le_mul_of_nonneg_right hu' (by positivity : 0 ≤ 1+t/2)) ?_
    nlinarith [sq_nonneg t]

lemma small {a : Plane} (h : S a ≤ 1/4) : T a ≤ 1/16 := by
  have hn := S_nonneg a
  unfold T η
  nlinarith

lemma radius (n : ℕ) : 0 < S (orbit n) ∧ S (orbit n) ≤ 1/4 := by
  induction n with
  | zero => norm_num [orbit, start, S]
  | succ n ih =>
    rw [orbit, recurrence]
    have ht : 0 ≤ T (orbit n) := sq_nonneg _
    have hu := small ih.2
    obtain ⟨hf, hg⟩ := factor_range ht hu
    exact ⟨mul_pos ih.1 (by linarith),
      (mul_le_of_le_one_right ih.1.le (by linarith)).trans ih.2⟩

lemma box_small {a : Plane} (h : S a ≤ 1) : box a := by
  unfold S at h
  unfold box inside
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> nlinarith [sq_nonneg a.1, sq_nonneg a.2]

lemma box_base (n : ℕ) : box (orbit n) :=
  box_small ((radius n).2.trans (by norm_num))

lemma box_front (n : ℕ) : box (lead (orbit n)) := by
  apply box_small
  rw [lead_sq]
  have h := (radius n).2
  have ht : 0 ≤ T (orbit n) := sq_nonneg _
  nlinarith [small h, mul_le_mul_of_nonneg_right h ht]

theorem actual_run : ExtraStep score mid base front := by
  refine ⟨?_, fun n => ⟨diagChoice (box_base n), (diag_advance _ _).symm,
    diagChoice (box_front n), ?_⟩⟩
  · simp [score, orbit, diag]
  · exact (diag_advance (orbit n) (lead (orbit n))).symm

theorem distance (n : ℕ) : nearest (base n) (S (orbit n)) :=
  exact_distance _ (box_base n)

def upperSlope := 8 * η^2
def lowerSlope := η^2 / 2

lemma clock_step (n : ℕ) :
    lowerSlope + 1 / S (orbit n)^2 ≤ 1 / S (orbit (n+1))^2 ∧
    1 / S (orbit (n+1))^2 ≤ upperSlope + 1 / S (orbit n)^2 := by
  have hn := (radius n).1
  have hn' := (radius (n+1)).1
  obtain ⟨lo, hi⟩ := potential_step (show 0 ≤ T (orbit n) from sq_nonneg _)
    (small (radius n).2)
  have eq := recurrence (orbit n)
  change S (orbit (n+1)) = _ at eq
  unfold lowerSlope upperSlope
  constructor
  · field_simp
    rw [eq]
    unfold T at hi ⊢
    linear_combination (2 * S (orbit n)^2) * hi
  · field_simp
    rw [eq]
    unfold T at lo ⊢
    linear_combination (S (orbit n)^2) * lo

theorem clock_bounds (n : ℕ) :
    16 + lowerSlope * n ≤ 1 / S (orbit n)^2 ∧
    1 / S (orbit n)^2 ≤ 16 + upperSlope * n := by
  induction n with
  | zero => norm_num [orbit, S, start]
  | succ n ih =>
    rw [Nat.cast_succ]
    obtain ⟨l,u⟩ := clock_step n
    constructor <;> linarith [ih.1, ih.2]


-- Even a tail bound allowing different equilibrium witnesses at every n fails.
def Geometric (p : ℕ → Profile) := ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
  ∃ N : ℕ, ∀ n ≥ N, ∃ q : Profile, Nash q ∧ distSq (p n) q ≤ C * ρ ^ n

theorem not_geometric : ¬ Geometric base := by
  rintro ⟨C, ρ, hC, hp, hρ, N, h⟩
  let d := ρ⁻¹ - 1
  have hd : 0 < d := sub_pos.mpr ((one_lt_inv₀ hp).mpr hρ)
  obtain ⟨k,hk⟩ := exists_nat_gt (17*C^2 / d^2)
  let n := N+k+1
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : 0 < (n : ℝ) := by linarith
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
  have hbig := (div_lt_iff₀ (sq_pos_of_pos hd)).mp (hk.trans_le hkn)
  obtain ⟨q,hq,he⟩ := h n (by omega)
  have hu := ((distance n).1 q hq).trans he
  have hs := (radius n).1
  have hb : (n : ℝ) * d ≤ (ρ⁻¹)^n := by
    have h1 := one_add_mul_le_pow (show -2 ≤ d by linarith) n
    rw [show 1 + d = ρ⁻¹ by unfold d; ring] at h1
    linarith
  have hb' : S (orbit n) * (n*d) ≤ C := by
    refine (mul_le_mul_of_nonneg_left hb hs.le).trans ?_
    rw [inv_pow, ← div_eq_mul_inv]
    exact (div_le_iff₀ (pow_pos hp n)).mpr hu
  have hclock : 1 ≤ 17 * (n : ℝ) * S (orbit n)^2 := by
    have h2 := (clock_bounds n).2
    have h3 : 16 + upperSlope * (n : ℝ) ≤ 17*n := by
      unfold upperSlope η
      linarith
    exact (div_le_iff₀ (sq_pos_of_pos hs)).mp (h2.trans h3)
  have h4 : (S (orbit n) * (n*d))^2 ≤ C^2 := by gcongr
  have h5 := mul_le_mul_of_nonneg_right hclock (show 0 ≤ (n : ℝ) * d^2 by positivity)
  nlinarith only [hbig, h4, h5]

theorem counterexample :
    ExtraStep score mid base front ∧
    (∀ n, nearest (base n) (S (orbit n))) ∧
    (∀ n : ℕ, 16 + lowerSlope * n ≤ 1 / S (orbit n)^2 ∧
      1 / S (orbit n)^2 ≤ 16 + upperSlope * n) ∧ ¬ Geometric base :=
  ⟨actual_run, distance, clock_bounds, not_geometric⟩

-- The table of pure payoff fields has this exact independent mixed extension.
-- A coordinate of the field is the payoff from the positive action.
def blend (x u v : ℝ) := (1-x)/2*u + (1+x)/2*v
def blendPair (x : ℝ) (a b : Plane) : Plane :=
  (blend x a.1 b.1, blend x a.2 b.2)
def blendAll (x : ℝ) (p q : Profile) : Profile :=
  (blendPair x p.1 q.1, blendPair x p.2.1 q.2.1, blendPair x p.2.2 q.2.2)

def integratePair (a : Plane) (f : Plane → Profile) : Profile :=
  blendAll a.1 (blendAll a.2 (f (-1,-1)) (f (-1,1)))
    (blendAll a.2 (f (1,-1)) (f (1,1)))

lemma integrate_first (a b c : Plane) :
    integratePair a (fun y => field (y,b,c)) = field (a,b,c) := by
  simp only [integratePair, field, blendAll, blendPair, blend, dot, turn, Prod.mk.injEq]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> ring

lemma integrate_second (a b c : Plane) :
    integratePair b (fun y => field (a,y,c)) = field (a,b,c) := by
  simp only [integratePair, field, blendAll, blendPair, blend, dot, turn, Prod.mk.injEq]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> ring

lemma integrate_third (a b c : Plane) :
    integratePair c (fun y => field (a,b,y)) = field (a,b,c) := by
  simp only [integratePair, field, blendAll, blendPair, blend, dot, turn, Prod.mk.injEq]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> ring

theorem mixed_extension (a b c : Plane) :
    integratePair a (fun x => integratePair b (fun y =>
      integratePair c (fun z => field (x,y,z)))) = field (a,b,c) := by
  simp only [integrate_third, integrate_second, integrate_first]

theorem opponents_only (a b c : Plane) (t : ℝ) :
    (field ((t,a.2),b,c)).1.1 = (field (a,b,c)).1.1 ∧
    (field ((a.1,t),b,c)).1.2 = (field (a,b,c)).1.2 ∧
    (field (a,(t,b.2),c)).2.1.1 = (field (a,b,c)).2.1.1 ∧
    (field (a,(b.1,t),c)).2.1.2 = (field (a,b,c)).2.1.2 ∧
    (field (a,b,(t,c.2))).2.2.1 = (field (a,b,c)).2.2.1 ∧
    (field (a,b,(c.1,t))).2.2.2 = (field (a,b,c)).2.2.2 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms mixed_extension
#print axioms opponents_only
#print axioms harmonic
#print axioms nash_iff
#print axioms lipschitz
#print axioms stepsize
#print axioms convexity
#print axioms actual_run
#print axioms recurrence
#print axioms distance
#print axioms clock_bounds
#print axioms not_geometric
#print axioms counterexample

end HarmonicRates
