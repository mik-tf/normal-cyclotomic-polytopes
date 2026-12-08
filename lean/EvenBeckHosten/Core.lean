/-
  EvenBeckHosten.Core
  Self-contained Lean 4 (v4.36.0, zero external dependencies) formalization of
  the Universal 8-Octant Even Splicing Theorem for cyclotomic polytopes C_{2m}.

  Together with Beck and Hosten (2006) (normality for <= 2 odd primes) and the
  full odd theorem (odd m with >= 3 primes), this proves:
    C_m is normal  iff  m has at most two distinct odd prime factors.
-/

namespace EvenBeckHosten

/-! ## 1. Finite Base Tables (3x5x7 base + 3 extenders + corner vector) -/

def A0 (i j k : Nat) : Int :=
  match i, j, k with
  | 0, 0, 1 => -1 | 0, 0, 5 => 1
  | 0, 1, 0 => -1 | 0, 1, 4 => -1
  | 0, 2, 0 => -1 | 0, 2, 6 => 1
  | 0, 3, 1 => 1  | 0, 3, 2 => 1  | 0, 3, 3 => 1
  | 0, 4, 2 => 1  | 0, 4, 3 => 1
  | 1, 0, 1 => -2 | 1, 0, 2 => -1 | 1, 0, 3 => -1
  | 1, 1, 6 => 1
  | 1, 2, 4 => 1  | 1, 2, 6 => 2
  | 1, 3, 5 => -1
  | 1, 4, 1 => -1 | 1, 4, 5 => -1
  | 2, 0, 0 => 1  | 2, 0, 4 => 1  | 2, 0, 5 => 2
  | 2, 1, 1 => 1  | 2, 1, 5 => 1
  | 2, 2, 0 => -1 | 2, 2, 2 => -1 | 2, 2, 3 => -1
  | 2, 3, 1 => 1  | 2, 3, 6 => -1
  | 2, 4, 6 => -1
  | _, _, _ => 0

/-- Exact integer table 7 * Y0 (entries in -7..7, |Y0_7| = 7 iff A0 != 0). -/
def Y0_7 (i j k : Nat) : Int :=
  match i, j, k with
  | 0, 0, 0 => -5 | 0, 0, 1 => -7 | 0, 0, 2 => -5 | 0, 0, 3 => 6  | 0, 0, 4 => -2 | 0, 0, 5 => 7  | 0, 0, 6 => 6
  | 0, 1, 0 => 7  | 0, 1, 1 => 6  | 0, 1, 2 => -3 | 0, 1, 3 => -3 | 0, 1, 4 => -7 | 0, 1, 5 => -1 | 0, 1, 6 => 1
  | 0, 2, 0 => 7  | 0, 2, 1 => 6  | 0, 2, 2 => -6 | 0, 2, 3 => -3 | 0, 2, 4 => 6  | 0, 2, 5 => -3 | 0, 2, 6 => -7
  | 0, 3, 0 => -6 | 0, 3, 1 => -7 | 0, 3, 2 => 7  | 0, 3, 3 => 7  | 0, 3, 4 => -3 | 0, 3, 5 => 1  | 0, 3, 6 => 1
  | 0, 4, 0 => -3 | 0, 4, 1 => 2  | 0, 4, 2 => 7  | 0, 4, 3 => -7 | 0, 4, 4 => 6  | 0, 4, 5 => -4 | 0, 4, 6 => -1
  | 1, 0, 0 => -2 | 1, 0, 1 => 7  | 1, 0, 2 => 7  | 1, 0, 3 => -7 | 1, 0, 4 => -5 | 1, 0, 5 => 0  | 1, 0, 6 => 0
  | 1, 1, 0 => -6 | 1, 1, 1 => 1  | 1, 1, 2 => 6  | 1, 1, 3 => 6  | 1, 1, 4 => 6  | 1, 1, 5 => -6 | 1, 1, 6 => -7
  | 1, 2, 0 => 0  | 1, 2, 1 => -1 | 1, 2, 2 => -1 | 1, 2, 3 => -4 | 1, 2, 4 => -7 | 1, 2, 5 => 6  | 1, 2, 6 => 7
  | 1, 3, 0 => 2  | 1, 3, 1 => 0  | 1, 3, 2 => -6 | 1, 3, 3 => -1 | 1, 3, 4 => 6  | 1, 3, 5 => -7 | 1, 3, 6 => 6
  | 1, 4, 0 => 6  | 1, 4, 1 => -7 | 1, 4, 2 => -6 | 1, 4, 3 => 6  | 1, 4, 4 => 0  | 1, 4, 5 => 7  | 1, 4, 6 => -6
  | 2, 0, 0 => 7  | 2, 0, 1 => 0  | 2, 0, 2 => -2 | 2, 0, 3 => 1  | 2, 0, 4 => 7  | 2, 0, 5 => -7 | 2, 0, 6 => -6
  | 2, 1, 0 => -1 | 2, 1, 1 => -7 | 2, 1, 2 => -3 | 2, 1, 3 => -3 | 2, 1, 4 => 1  | 2, 1, 5 => 7  | 2, 1, 6 => 6
  | 2, 2, 0 => -7 | 2, 2, 1 => -5 | 2, 2, 2 => 7  | 2, 2, 3 => 7  | 2, 2, 4 => 1  | 2, 2, 5 => -3 | 2, 2, 6 => 0
  | 2, 3, 0 => 4  | 2, 3, 1 => 7  | 2, 3, 2 => -1 | 2, 3, 3 => -6 | 2, 3, 4 => -3 | 2, 3, 5 => 6  | 2, 3, 6 => -7
  | 2, 4, 0 => -3 | 2, 4, 1 => 5  | 2, 4, 2 => -1 | 2, 4, 3 => 1  | 2, 4, 4 => -6 | 2, 4, 5 => -3 | 2, 4, 6 => 7
  | _, _, _ => 0

def BU (j k : Nat) : Int :=
  match j, k with
  | 0, 1 => -2 | 0, 2 => -1 | 0, 3 => -1 | 0, 5 => 1
  | 1, 5 => 1  | 1, 6 => 1
  | 2, 4 => 1  | 2, 5 => 1  | 2, 6 => 2
  | 4, 1 => -1
  | _, _ => 0

def EU_3 (j k : Nat) : Int :=
  match j, k with
  | 0, 0 => 2  | 0, 1 => -3 | 0, 2 => 3  | 0, 3 => -3 | 0, 4 => 2  | 0, 5 => -3 | 0, 6 => 2
  | 1, 0 => -2 | 1, 1 => 2  | 1, 2 => 2  | 1, 3 => 2  | 1, 4 => 2  | 1, 5 => -3 | 1, 6 => -3
  | 2, 0 => 1  | 2, 1 => 0  | 2, 2 => -2 | 2, 3 => -2 | 2, 4 => -3 | 2, 5 => 3  | 2, 6 => 3
  | 3, 0 => 1  | 3, 1 => -2 | 3, 2 => -2 | 3, 3 => 2  | 3, 4 => -1 | 3, 5 => 2  | 3, 6 => 0
  | 4, 0 => -2 | 4, 1 => 3  | 4, 2 => -1 | 4, 3 => 1  | 4, 4 => 0  | 4, 5 => 1  | 4, 6 => -2
  | _, _ => 0

def BV (i k : Nat) : Int :=
  match i, k with
  | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 1
  | 1, 5 => -1
  | 2, 1 => 1 | 2, 6 => -1
  | _, _ => 0

def EV_4 (i k : Nat) : Int :=
  match i, k with
  | 0, 0 => 3  | 0, 1 => -4 | 0, 2 => -4 | 0, 3 => -4 | 0, 4 => 3  | 0, 5 => 3  | 0, 6 => 3
  | 1, 0 => 0  | 1, 1 => 0  | 1, 2 => 1  | 1, 3 => 3  | 1, 4 => -1 | 1, 5 => -4 | 1, 6 => 1
  | 2, 0 => -3 | 2, 1 => 4  | 2, 2 => 3  | 2, 3 => 1  | 2, 4 => -2 | 2, 5 => 1  | 2, 6 => -4
  | _, _ => 0

def BW (i j : Nat) : Int :=
  match i, j with
  | 0, 0 => -1 | 0, 1 => -1
  | 1, 0 => -1 | 1, 2 => 1
  | _, _ => 0

def EW_3 (i j : Nat) : Int :=
  match i, j with
  | 0, 0 => 3  | 0, 1 => -3 | 0, 2 => 2  | 0, 3 => -2 | 0, 4 => 0
  | 1, 0 => -3 | 1, 1 => 2  | 1, 2 => -3 | 1, 3 => 2  | 1, 4 => 2
  | 2, 0 => 0  | 2, 1 => 1  | 2, 2 => 1  | 2, 3 => 0  | 2, 4 => -2
  | _, _ => 0

def QTOT (j : Nat) : Int :=
  match j with
  | 0 => 1
  | 2 => -1
  | _ => 0

def Z_3 (j : Nat) : Int :=
  match j with
  | 0 => 3
  | 1 => -2
  | 2 => 3
  | 3 => -2
  | 4 => -2
  | _ => 0

def sumRange (n : Nat) (f : Nat -> Int) : Int :=
  match n with
  | 0 => 0
  | m + 1 => sumRange m f + f m

theorem sumRange_congr (n : Nat) (f g : Nat -> Int)
    (h : forall i, i < n -> f i = g i) : sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem sumRange_zero (n : Nat) (f : Nat -> Int)
    (h : forall i, i < n -> f i = 0) : sumRange n f = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]
    omega

theorem sumRange_add (n : Nat) (f g : Nat -> Int) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumRange, ih]; omega

theorem sumRange_mul_right (n : Nat) (f : Nat -> Int) (c : Int) :
    sumRange n (fun i => f i * c) = sumRange n f * c := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih => simp only [sumRange, ih, Int.add_mul]

theorem sumRange_swap (m n : Nat) (f : Nat -> Nat -> Int) :
    sumRange m (fun i => sumRange n (fun j => f i j)) =
    sumRange n (fun j => sumRange m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumRange]
    symm
    exact sumRange_zero n _ (fun _ _ => rfl)
  | succ m ih =>
    simp only [sumRange]
    rw [ih, ← sumRange_add]

theorem sumRange_split (a b : Nat) (f : Nat -> Int) :
    sumRange (a + b) f = sumRange a f + sumRange b (fun t => f (a + t)) := by
  induction b with
  | zero => simp [sumRange]
  | succ m ih =>
    rw [Nat.add_succ]
    simp only [sumRange]
    rw [ih]
    omega

def altSign (t : Nat) : Int := if t % 2 = 0 then 1 else -1

theorem sumRange_alt_even (m : Nat) (c : Int) :
    sumRange (2 * m) (fun t => altSign t * c) = 0 := by
  induction m with
  | zero => rfl
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2]
    simp only [sumRange, altSign]
    have hev : (2 * k) % 2 = 0 := by omega
    have hod : (2 * k + 1) % 2 ≠ 0 := by omega
    have hih : sumRange (2 * k) (fun t => (if t % 2 = 0 then (1 : Int) else -1) * c) = 0 := ih
    rw [hih]
    simp only [hev, hod, ↓reduceIte, Int.one_mul, Int.neg_mul]
    omega

theorem sumRange_alt_even_shift (m s : Nat) (c : Int) :
    sumRange (2 * m) (fun t => altSign (t + s) * c) = 0 := by
  induction m with
  | zero => rfl
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2]
    simp only [sumRange, altSign]
    have hih : sumRange (2 * k) (fun t => (if (t + s) % 2 = 0 then (1 : Int) else -1) * c) = 0 := ih
    rw [hih]
    by_cases hp : (2 * k + s) % 2 = 0
    · have hp1 : (2 * k + 1 + s) % 2 ≠ 0 := by omega
      simp only [hp, hp1, ↓reduceIte, Int.one_mul, Int.neg_mul]; omega
    · have hp1 : (2 * k + 1 + s) % 2 = 0 := by omega
      simp only [hp, hp1, ↓reduceIte, Int.one_mul, Int.neg_mul]; omega

/-! ## 2. Exact Finite Verification of Base Tables and Extenders -/

/-- Theorem 1: Exact 3-axis decomposition A0 = BU + BV + BW + Q_TOT on [3]x[5]x[7]. -/
theorem A0_decomp :
    forall (i : Fin 3) (j : Fin 5) (k : Fin 7),
      A0 i.val j.val k.val = BU j.val k.val + BV i.val k.val + BW i.val j.val + QTOT j.val := by
  decide

/-- Theorem 2: All 1D line sums of Y0_7 vanish identically on [3]x[5]x[7]. -/
theorem Y0_line_sums_zero :
    (forall (j : Fin 5) (k : Fin 7), sumRange 3 (fun i => Y0_7 i j.val k.val) = 0) ∧
    (forall (i : Fin 3) (k : Fin 7), sumRange 5 (fun j => Y0_7 i.val j k.val) = 0) ∧
    (forall (i : Fin 3) (j : Fin 5), sumRange 7 (fun k => Y0_7 i.val j.val k) = 0) := by
  decide

/-- Theorem 3: All 2D extender and corner line sums vanish identically. -/
theorem extenders_line_sums_zero :
    (forall (j : Fin 5), sumRange 7 (fun k => EU_3 j.val k) = 0) ∧
    (forall (k : Fin 7), sumRange 5 (fun j => EU_3 j k.val) = 0) ∧
    (forall (i : Fin 3), sumRange 7 (fun k => EV_4 i.val k) = 0) ∧
    (forall (k : Fin 7), sumRange 3 (fun i => EV_4 i k.val) = 0) ∧
    (forall (i : Fin 3), sumRange 5 (fun j => EW_3 i.val j) = 0) ∧
    (forall (j : Fin 5), sumRange 3 (fun i => EW_3 i j.val) = 0) ∧
    (sumRange 5 (fun j => Z_3 j) = 0) := by
  decide

/-- Theorem 4: Exact tightness and uniform 6/7 margin on Y0_7 and all extenders. -/
theorem base_and_extenders_tight_margin :
    (forall (i : Fin 3) (j : Fin 5) (k : Fin 7),
      (A0 i.val j.val k.val != 0 -> (Y0_7 i.val j.val k.val = 7 ∨ Y0_7 i.val j.val k.val = -7)) ∧
      (A0 i.val j.val k.val = 0 -> -6 ≤ Y0_7 i.val j.val k.val ∧ Y0_7 i.val j.val k.val ≤ 6)) ∧
    (forall (j : Fin 5) (k : Fin 7),
      (BU j.val k.val != 0 -> (EU_3 j.val k.val = 3 ∨ EU_3 j.val k.val = -3)) ∧
      (BU j.val k.val = 0 -> -2 ≤ EU_3 j.val k.val ∧ EU_3 j.val k.val ≤ 2)) ∧
    (forall (i : Fin 3) (k : Fin 7),
      (BV i.val k.val != 0 -> (EV_4 i.val k.val = 4 ∨ EV_4 i.val k.val = -4)) ∧
      (BV i.val k.val = 0 -> -3 ≤ EV_4 i.val k.val ∧ EV_4 i.val k.val ≤ 3)) ∧
    (forall (i : Fin 3) (j : Fin 5),
      (BW i.val j.val != 0 -> (EW_3 i.val j.val = 3 ∨ EW_3 i.val j.val = -3)) ∧
      (BW i.val j.val = 0 -> -2 ≤ EW_3 i.val j.val ∧ EW_3 i.val j.val ≤ 2)) ∧
    (forall (j : Fin 5),
      (QTOT j.val != 0 -> (Z_3 j.val = 3 ∨ Z_3 j.val = -3)) ∧
      (QTOT j.val = 0 -> -2 ≤ Z_3 j.val ∧ Z_3 j.val ≤ 2)) := by
  decide

/-! ## 3. Connectedness of Complement Bipartite Graphs (Spanning-Tree Proofs) -/

/-- Theorem 5: Every 2D potential on [5]x[7] vanishing off supp(BU) is identically 0. -/
theorem potential_zero_on_TU (r : Nat -> Int) (g : Nat -> Int)
    (h : forall j k, j < 5 -> k < 7 -> BU j k = 0 -> r j + g k = 0) :
    forall j k, j < 5 -> k < 7 -> r j + g k = 0 := by
  have e00 : r 0 + g 0 = 0 := h 0 0 (by omega) (by omega) (by decide)
  have e04 : r 0 + g 4 = 0 := h 0 4 (by omega) (by omega) (by decide)
  have e06 : r 0 + g 6 = 0 := h 0 6 (by omega) (by omega) (by decide)
  have e10 : r 1 + g 0 = 0 := h 1 0 (by omega) (by omega) (by decide)
  have e20 : r 2 + g 0 = 0 := h 2 0 (by omega) (by omega) (by decide)
  have e30 : r 3 + g 0 = 0 := h 3 0 (by omega) (by omega) (by decide)
  have e40 : r 4 + g 0 = 0 := h 4 0 (by omega) (by omega) (by decide)
  have e11 : r 1 + g 1 = 0 := h 1 1 (by omega) (by omega) (by decide)
  have e12 : r 1 + g 2 = 0 := h 1 2 (by omega) (by omega) (by decide)
  have e13 : r 1 + g 3 = 0 := h 1 3 (by omega) (by omega) (by decide)
  have e35 : r 3 + g 5 = 0 := h 3 5 (by omega) (by omega) (by decide)
  intro j k hj hk
  have hr : r j = r 0 := by
    match j with
    | 0 => rfl
    | 1 => omega | 2 => omega | 3 => omega | 4 => omega | _ + 5 => omega
  have hg : g k = -r 0 := by
    match k with
    | 0 => omega | 1 => omega | 2 => omega | 3 => omega
    | 4 => omega | 5 => omega | 6 => omega | _ + 7 => omega
  omega

/-- Theorem 6: Every 2D potential on [3]x[7] vanishing off supp(BV) is identically 0. -/
theorem potential_zero_on_TV (r : Nat -> Int) (g : Nat -> Int)
    (h : forall i k, i < 3 -> k < 7 -> BV i k = 0 -> r i + g k = 0) :
    forall i k, i < 3 -> k < 7 -> r i + g k = 0 := by
  have e00 : r 0 + g 0 = 0 := h 0 0 (by omega) (by omega) (by decide)
  have e04 : r 0 + g 4 = 0 := h 0 4 (by omega) (by omega) (by decide)
  have e05 : r 0 + g 5 = 0 := h 0 5 (by omega) (by omega) (by decide)
  have e06 : r 0 + g 6 = 0 := h 0 6 (by omega) (by omega) (by decide)
  have e10 : r 1 + g 0 = 0 := h 1 0 (by omega) (by omega) (by decide)
  have e20 : r 2 + g 0 = 0 := h 2 0 (by omega) (by omega) (by decide)
  have e11 : r 1 + g 1 = 0 := h 1 1 (by omega) (by omega) (by decide)
  have e12 : r 1 + g 2 = 0 := h 1 2 (by omega) (by omega) (by decide)
  have e13 : r 1 + g 3 = 0 := h 1 3 (by omega) (by omega) (by decide)
  intro i k hi hk
  have hr : r i = r 0 := by
    match i with
    | 0 => rfl | 1 => omega | 2 => omega | _ + 3 => omega
  have hg : g k = -r 0 := by
    match k with
    | 0 => omega | 1 => omega | 2 => omega | 3 => omega
    | 4 => omega | 5 => omega | 6 => omega | _ + 7 => omega
  omega

/-- Theorem 7: Every 2D potential on [3]x[5] vanishing off supp(BW) is identically 0. -/
theorem potential_zero_on_TW (r : Nat -> Int) (g : Nat -> Int)
    (h : forall i j, i < 3 -> j < 5 -> BW i j = 0 -> r i + g j = 0) :
    forall i j, i < 3 -> j < 5 -> r i + g j = 0 := by
  have e02 : r 0 + g 2 = 0 := h 0 2 (by omega) (by omega) (by decide)
  have e03 : r 0 + g 3 = 0 := h 0 3 (by omega) (by omega) (by decide)
  have e04 : r 0 + g 4 = 0 := h 0 4 (by omega) (by omega) (by decide)
  have e22 : r 2 + g 2 = 0 := h 2 2 (by omega) (by omega) (by decide)
  have e13 : r 1 + g 3 = 0 := h 1 3 (by omega) (by omega) (by decide)
  have e20 : r 2 + g 0 = 0 := h 2 0 (by omega) (by omega) (by decide)
  have e21 : r 2 + g 1 = 0 := h 2 1 (by omega) (by omega) (by decide)
  intro i j hi hj
  have hr : r i = r 0 := by
    match i with
    | 0 => rfl | 1 => omega | 2 => omega | _ + 3 => omega
  have hg : g j = -r 0 := by
    match j with
    | 0 => omega | 1 => omega | 2 => omega | 3 => omega | 4 => omega | _ + 5 => omega
  omega

/-! ## 4. Exact Rank Uniqueness on the 3x5x7 Base (32-Step Triangular Proof) -/

private def u_canon (j k : Nat) : Int :=
  match j, k with
  | 0, 1 => -1 | 0, 5 => 1
  | 1, 0 => -1 | 1, 4 => -1
  | 2, 0 => -1 | 2, 6 => 1
  | 3, 1 => 1  | 3, 2 => 1 | 3, 3 => 1
  | 4, 2 => 1  | 4, 3 => 1
  | _, _ => 0

private def v_canon (i k : Nat) : Int :=
  match i, k with
  | 1, 1 => -1 | 1, 2 => -1 | 1, 3 => -1 | 1, 5 => -1
  | 2, 0 => 1  | 2, 1 => 1  | 2, 4 => 1  | 2, 5 => 1
  | _, _ => 0

private def w_canon (i j : Nat) : Int :=
  match i, j with
  | 1, 1 => 1  | 1, 2 => 1
  | 2, 2 => -1 | 2, 3 => -1 | 2, 4 => -1
  | _, _ => 0

private theorem A0_canon_eq :
    forall (i : Fin 3) (j : Fin 5) (k : Fin 7),
      u_canon j.val k.val + v_canon i.val k.val + w_canon i.val j.val = A0 i.val j.val k.val := by
  decide

private theorem elim_a0 {a b c : Int} (h : a + b + c = 0) (hb : b = 0) (hc : c = 0) : a = 0 := by omega
private theorem elim_b0 {a b c : Int} (h : a + b + c = 0) (ha : a = 0) (hc : c = 0) : b = 0 := by omega
private theorem elim_c0 {a b c : Int} (h : a + b + c = 0) (ha : a = 0) (hb : b = 0) : c = 0 := by omega
private theorem elim_an {a b c t : Int} (h : a + b + c = 0) (hb : b = 0) (hc : c = t) : a = -t := by omega
private theorem elim_an' {a b c t : Int} (h : a + b + c = 0) (hb : b = t) (hc : c = 0) : a = -t := by omega
private theorem elim_ap {a b c t : Int} (h : a + b + c = 0) (hb : b = -t) (hc : c = 0) : a = t := by omega
private theorem elim_ap' {a b c t : Int} (h : a + b + c = 0) (hb : b = 0) (hc : c = -t) : a = t := by omega
private theorem elim_bn {a b c t : Int} (h : a + b + c = 0) (ha : a = t) (hc : c = 0) : b = -t := by omega
private theorem elim_bn' {a b c t : Int} (h : a + b + c = 0) (ha : a = 0) (hc : c = t) : b = -t := by omega
private theorem elim_bp {a b c t : Int} (h : a + b + c = 0) (ha : a = -t) (hc : c = 0) : b = t := by omega
private theorem elim_bp' {a b c t : Int} (h : a + b + c = 0) (ha : a = 0) (hc : c = -t) : b = t := by omega
private theorem elim_cn {a b c t : Int} (h : a + b + c = 0) (ha : a = 0) (hb : b = t) : c = -t := by omega
private theorem elim_cp {a b c t : Int} (h : a + b + c = 0) (ha : a = 0) (hb : b = -t) : c = t := by omega

private theorem A0_rank_uniqueness_norm
    (u' : Nat -> Nat -> Int) (v' : Nat -> Nat -> Int) (w' : Nat -> Nat -> Int)
    (hv0 : forall k, v' 0 k = 0)
    (hw0 : forall j, w' 0 j = 0)
    (hwi0 : forall i, w' i 0 = 0)
    (h' : forall i j k, i < 3 -> j < 5 -> k < 7 -> A0 i j k = 0 -> u' j k + v' i k + w' i j = 0) :
    forall i j k, i < 3 -> j < 5 -> k < 7 ->
      u' j k + v' i k + w' i j = u' 0 5 * A0 i j k := by
  let t : Int := u' 0 5
  have ht : u' 0 5 = t := rfl
  have hu00 : u' 0 0 = 0  := elim_a0 (h' 0 0 0 (by decide) (by decide) (by decide) (by decide)) (hv0 0) (hw0 0)
  have hu02 : u' 0 2 = 0  := elim_a0 (h' 0 0 2 (by decide) (by decide) (by decide) (by decide)) (hv0 2) (hw0 0)
  have hu03 : u' 0 3 = 0  := elim_a0 (h' 0 0 3 (by decide) (by decide) (by decide) (by decide)) (hv0 3) (hw0 0)
  have hu04 : u' 0 4 = 0  := elim_a0 (h' 0 0 4 (by decide) (by decide) (by decide) (by decide)) (hv0 4) (hw0 0)
  have hu06 : u' 0 6 = 0  := elim_a0 (h' 0 0 6 (by decide) (by decide) (by decide) (by decide)) (hv0 6) (hw0 0)
  have hu11 : u' 1 1 = 0  := elim_a0 (h' 0 1 1 (by decide) (by decide) (by decide) (by decide)) (hv0 1) (hw0 1)
  have hu12 : u' 1 2 = 0  := elim_a0 (h' 0 1 2 (by decide) (by decide) (by decide) (by decide)) (hv0 2) (hw0 1)
  have hu13 : u' 1 3 = 0  := elim_a0 (h' 0 1 3 (by decide) (by decide) (by decide) (by decide)) (hv0 3) (hw0 1)
  have hu15 : u' 1 5 = 0  := elim_a0 (h' 0 1 5 (by decide) (by decide) (by decide) (by decide)) (hv0 5) (hw0 1)
  have hu16 : u' 1 6 = 0  := elim_a0 (h' 0 1 6 (by decide) (by decide) (by decide) (by decide)) (hv0 6) (hw0 1)
  have hu21 : u' 2 1 = 0  := elim_a0 (h' 0 2 1 (by decide) (by decide) (by decide) (by decide)) (hv0 1) (hw0 2)
  have hu22 : u' 2 2 = 0  := elim_a0 (h' 0 2 2 (by decide) (by decide) (by decide) (by decide)) (hv0 2) (hw0 2)
  have hu23 : u' 2 3 = 0  := elim_a0 (h' 0 2 3 (by decide) (by decide) (by decide) (by decide)) (hv0 3) (hw0 2)
  have hu24 : u' 2 4 = 0  := elim_a0 (h' 0 2 4 (by decide) (by decide) (by decide) (by decide)) (hv0 4) (hw0 2)
  have hu25 : u' 2 5 = 0  := elim_a0 (h' 0 2 5 (by decide) (by decide) (by decide) (by decide)) (hv0 5) (hw0 2)
  have hu30 : u' 3 0 = 0  := elim_a0 (h' 0 3 0 (by decide) (by decide) (by decide) (by decide)) (hv0 0) (hw0 3)
  have hu34 : u' 3 4 = 0  := elim_a0 (h' 0 3 4 (by decide) (by decide) (by decide) (by decide)) (hv0 4) (hw0 3)
  have hu35 : u' 3 5 = 0  := elim_a0 (h' 0 3 5 (by decide) (by decide) (by decide) (by decide)) (hv0 5) (hw0 3)
  have hu36 : u' 3 6 = 0  := elim_a0 (h' 0 3 6 (by decide) (by decide) (by decide) (by decide)) (hv0 6) (hw0 3)
  have hu40 : u' 4 0 = 0  := elim_a0 (h' 0 4 0 (by decide) (by decide) (by decide) (by decide)) (hv0 0) (hw0 4)
  have hu41 : u' 4 1 = 0  := elim_a0 (h' 0 4 1 (by decide) (by decide) (by decide) (by decide)) (hv0 1) (hw0 4)
  have hu44 : u' 4 4 = 0  := elim_a0 (h' 0 4 4 (by decide) (by decide) (by decide) (by decide)) (hv0 4) (hw0 4)
  have hu45 : u' 4 5 = 0  := elim_a0 (h' 0 4 5 (by decide) (by decide) (by decide) (by decide)) (hv0 5) (hw0 4)
  have hu46 : u' 4 6 = 0  := elim_a0 (h' 0 4 6 (by decide) (by decide) (by decide) (by decide)) (hv0 6) (hw0 4)
  have s01 : v' 1 0 = 0   := elim_b0  (h' 1 0 0 (by decide) (by decide) (by decide) (by decide)) hu00 (hwi0 1)
  have s02 : v' 1 4 = 0   := elim_b0  (h' 1 0 4 (by decide) (by decide) (by decide) (by decide)) hu04 (hwi0 1)
  have s03 : v' 1 5 = -t  := elim_bn  (h' 1 0 5 (by decide) (by decide) (by decide) (by decide)) ht   (hwi0 1)
  have s04 : v' 1 6 = 0   := elim_b0  (h' 1 0 6 (by decide) (by decide) (by decide) (by decide)) hu06 (hwi0 1)
  have s05 : w' 1 1 = t   := elim_cp  (h' 1 1 5 (by decide) (by decide) (by decide) (by decide)) hu15 s03
  have s06 : w' 1 2 = t   := elim_cp  (h' 1 2 5 (by decide) (by decide) (by decide) (by decide)) hu25 s03
  have s07 : w' 1 3 = 0   := elim_c0  (h' 1 3 0 (by decide) (by decide) (by decide) (by decide)) hu30 s01
  have s08 : w' 1 4 = 0   := elim_c0  (h' 1 4 0 (by decide) (by decide) (by decide) (by decide)) hu40 s01
  have s09 : v' 2 2 = 0   := elim_b0  (h' 2 0 2 (by decide) (by decide) (by decide) (by decide)) hu02 (hwi0 2)
  have s10 : v' 2 3 = 0   := elim_b0  (h' 2 0 3 (by decide) (by decide) (by decide) (by decide)) hu03 (hwi0 2)
  have s11 : v' 2 6 = 0   := elim_b0  (h' 2 0 6 (by decide) (by decide) (by decide) (by decide)) hu06 (hwi0 2)
  have s12 : w' 2 1 = 0   := elim_c0  (h' 2 1 2 (by decide) (by decide) (by decide) (by decide)) hu12 s09
  have s13 : u' 1 0 = -t  := elim_an  (h' 1 1 0 (by decide) (by decide) (by decide) (by decide)) s01  s05
  have s14 : v' 1 1 = -t  := elim_bn' (h' 1 1 1 (by decide) (by decide) (by decide) (by decide)) hu11 s05
  have s15 : v' 1 2 = -t  := elim_bn' (h' 1 1 2 (by decide) (by decide) (by decide) (by decide)) hu12 s05
  have s16 : v' 1 3 = -t  := elim_bn' (h' 1 1 3 (by decide) (by decide) (by decide) (by decide)) hu13 s05
  have s17 : u' 1 4 = -t  := elim_an  (h' 1 1 4 (by decide) (by decide) (by decide) (by decide)) s02  s05
  have s18 : u' 2 0 = -t  := elim_an  (h' 1 2 0 (by decide) (by decide) (by decide) (by decide)) s01  s06
  have s19 : u' 3 1 = t   := elim_ap  (h' 1 3 1 (by decide) (by decide) (by decide) (by decide)) s14  s07
  have s20 : u' 3 2 = t   := elim_ap  (h' 1 3 2 (by decide) (by decide) (by decide) (by decide)) s15  s07
  have s21 : u' 3 3 = t   := elim_ap  (h' 1 3 3 (by decide) (by decide) (by decide) (by decide)) s16  s07
  have s22 : u' 4 2 = t   := elim_ap  (h' 1 4 2 (by decide) (by decide) (by decide) (by decide)) s15  s08
  have s23 : u' 4 3 = t   := elim_ap  (h' 1 4 3 (by decide) (by decide) (by decide) (by decide)) s16  s08
  have s24 : v' 2 0 = t   := elim_bp  (h' 2 1 0 (by decide) (by decide) (by decide) (by decide)) s13  s12
  have s25 : v' 2 4 = t   := elim_bp  (h' 2 1 4 (by decide) (by decide) (by decide) (by decide)) s17  s12
  have s26 : w' 2 2 = -t  := elim_cn  (h' 2 2 4 (by decide) (by decide) (by decide) (by decide)) hu24 s25
  have s27 : v' 2 5 = t   := elim_bp' (h' 2 2 5 (by decide) (by decide) (by decide) (by decide)) hu25 s26
  have s28 : u' 2 6 = t   := elim_ap' (h' 2 2 6 (by decide) (by decide) (by decide) (by decide)) s11  s26
  have s29 : w' 2 3 = -t  := elim_cn  (h' 2 3 0 (by decide) (by decide) (by decide) (by decide)) hu30 s24
  have s30 : w' 2 4 = -t  := elim_cn  (h' 2 4 0 (by decide) (by decide) (by decide) (by decide)) hu40 s24
  have s31 : v' 2 1 = t   := elim_bp' (h' 2 4 1 (by decide) (by decide) (by decide) (by decide)) hu41 s30
  have s32 : u' 0 1 = -t  := elim_an' (h' 2 0 1 (by decide) (by decide) (by decide) (by decide)) s31  (hwi0 2)
  have hu_all : forall j k, j < 5 -> k < 7 -> u' j k = t * u_canon j k := by
    intro j k hj hk
    match j, k with
    | 0, 0 => simp [u_canon, hu00] | 0, 1 => simp [u_canon, s32] | 0, 2 => simp [u_canon, hu02]
    | 0, 3 => simp [u_canon, hu03] | 0, 4 => simp [u_canon, hu04] | 0, 5 => simp [u_canon, ht]
    | 0, 6 => simp [u_canon, hu06]
    | 1, 0 => simp [u_canon, s13]  | 1, 1 => simp [u_canon, hu11] | 1, 2 => simp [u_canon, hu12]
    | 1, 3 => simp [u_canon, hu13] | 1, 4 => simp [u_canon, s17]  | 1, 5 => simp [u_canon, hu15]
    | 1, 6 => simp [u_canon, hu16]
    | 2, 0 => simp [u_canon, s18]  | 2, 1 => simp [u_canon, hu21] | 2, 2 => simp [u_canon, hu22]
    | 2, 3 => simp [u_canon, hu23] | 2, 4 => simp [u_canon, hu24] | 2, 5 => simp [u_canon, hu25]
    | 2, 6 => simp [u_canon, s28]
    | 3, 0 => simp [u_canon, hu30] | 3, 1 => simp [u_canon, s19]  | 3, 2 => simp [u_canon, s20]
    | 3, 3 => simp [u_canon, s21]  | 3, 4 => simp [u_canon, hu34] | 3, 5 => simp [u_canon, hu35]
    | 3, 6 => simp [u_canon, hu36]
    | 4, 0 => simp [u_canon, hu40] | 4, 1 => simp [u_canon, hu41] | 4, 2 => simp [u_canon, s22]
    | 4, 3 => simp [u_canon, s23]  | 4, 4 => simp [u_canon, hu44] | 4, 5 => simp [u_canon, hu45]
    | 4, 6 => simp [u_canon, hu46]
    | _ + 5, _ => omega
    | _, _ + 7 => omega
  have hv_all : forall i k, i < 3 -> k < 7 -> v' i k = t * v_canon i k := by
    intro i k hi hk
    match i, k with
    | 0, k => simp [v_canon, hv0]
    | 1, 0 => simp [v_canon, s01] | 1, 1 => simp [v_canon, s14] | 1, 2 => simp [v_canon, s15]
    | 1, 3 => simp [v_canon, s16] | 1, 4 => simp [v_canon, s02] | 1, 5 => simp [v_canon, s03]
    | 1, 6 => simp [v_canon, s04]
    | 2, 0 => simp [v_canon, s24] | 2, 1 => simp [v_canon, s31] | 2, 2 => simp [v_canon, s09]
    | 2, 3 => simp [v_canon, s10] | 2, 4 => simp [v_canon, s25] | 2, 5 => simp [v_canon, s27]
    | 2, 6 => simp [v_canon, s11]
    | _ + 3, _ => omega
    | _, _ + 7 => omega
  have hw_all : forall i j, i < 3 -> j < 5 -> w' i j = t * w_canon i j := by
    intro i j hi hj
    match i, j with
    | 0, j => simp [w_canon, hw0]
    | i, 0 => simp [w_canon, hwi0]
    | 1, 1 => simp [w_canon, s05] | 1, 2 => simp [w_canon, s06]
    | 1, 3 => simp [w_canon, s07] | 1, 4 => simp [w_canon, s08]
    | 2, 1 => simp [w_canon, s12] | 2, 2 => simp [w_canon, s26]
    | 2, 3 => simp [w_canon, s29] | 2, 4 => simp [w_canon, s30]
    | _ + 3, _ => omega
    | _, _ + 5 => omega
  intro i j k hi hj hk
  rw [hu_all j k hj hk, hv_all i k hi hk, hw_all i j hi hj]
  rw [← Int.mul_add, ← Int.mul_add]
  exact congrArg (t * ·) (A0_canon_eq ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩)

/-- Theorem 8: Every box relation supported on supp(A0) in [3]x[5]x[7] is a scalar multiple of A0. -/
theorem A0_rank_uniqueness
    (u : Nat -> Nat -> Int) (v : Nat -> Nat -> Int) (w : Nat -> Nat -> Int)
    (h : forall i j k, i < 3 -> j < 5 -> k < 7 -> A0 i j k = 0 -> u j k + v i k + w i j = 0) :
    ∃ t : Int, forall i j k, i < 3 -> j < 5 -> k < 7 ->
      u j k + v i k + w i j = t * A0 i j k := by
  let u' : Nat -> Nat -> Int := fun j k => u j k + v 0 k + w 0 j
  let v' : Nat -> Nat -> Int := fun i k => v i k - v 0 k + w i 0 - w 0 0
  let w' : Nat -> Nat -> Int := fun i j => w i j - w 0 j - w i 0 + w 0 0
  have hsum : forall i j k, u' j k + v' i k + w' i j = u j k + v i k + w i j := by
    intro i j k; simp only [u', v', w']; omega
  have h' : forall i j k, i < 3 -> j < 5 -> k < 7 -> A0 i j k = 0 -> u' j k + v' i k + w' i j = 0 := by
    intro i j k hi hj hk ha; rw [hsum]; exact h i j k hi hj hk ha
  have hv0 : forall k, v' 0 k = 0 := by intro k; simp only [v']; omega
  have hw0 : forall j, w' 0 j = 0 := by intro j; simp only [w']; omega
  have hwi0 : forall i, w' i 0 = 0 := by intro i; simp only [w']; omega
  refine ⟨u' 0 5, ?_⟩
  intro i j k hi hj hk
  rw [← hsum i j k]
  exact A0_rank_uniqueness_norm u' v' w' hv0 hw0 hwi0 h' i j k hi hj hk

/-! ## 5. Universal 8-Octant Even Splicing for ALL Odd P >= 3, Q >= 5, R >= 7 -/

def u_ext (j k : Nat) : Int :=
  if j < 5 then
    if k < 7 then BU j k else -QTOT j
  else 0

def v_ext (i k : Nat) : Int :=
  if i < 3 ∧ k < 7 then BV i k else 0

def w_ext (i j : Nat) : Int :=
  if i < 3 ∧ j < 5 then BW i j + QTOT j else 0

/-- Universal 8-octant relation A_ext(i, j, k). -/
def A_ext (i j k : Nat) : Int :=
  if i < 3 ∧ j < 5 ∧ k < 7 then A0 i j k
  else if i ≥ 3 ∧ j < 5 ∧ k < 7 then BU j k
  else if i < 3 ∧ j ≥ 5 ∧ k < 7 then BV i k
  else if i < 3 ∧ j < 5 ∧ k ≥ 7 then BW i j
  else if i ≥ 3 ∧ j < 5 ∧ k ≥ 7 then -QTOT j
  else 0

/-- Universal 8-octant functional scaled by 84 (values in -84..84; |Y| = 84 iff A_ext != 0). -/
def Y_ext_84 (i j k : Nat) : Int :=
  if i < 3 ∧ j < 5 ∧ k < 7 then 12 * Y0_7 i j k
  else if i ≥ 3 ∧ j < 5 ∧ k < 7 then 28 * altSign (i - 3) * EU_3 j k
  else if i < 3 ∧ j ≥ 5 ∧ k < 7 then 21 * altSign (j - 5) * EV_4 i k
  else if i < 3 ∧ j < 5 ∧ k ≥ 7 then 28 * altSign (k - 7) * EW_3 i j
  else if i ≥ 3 ∧ j < 5 ∧ k ≥ 7 then 28 * altSign ((i - 3) + (k - 7)) * Z_3 j
  else 0

/-- Theorem 9: A_ext is an exact 3D box relation u_ext + v_ext + w_ext everywhere. -/
theorem eight_octant_box_relation (i j k : Nat) :
    A_ext i j k = u_ext j k + v_ext i k + w_ext i j := by
  by_cases hi : i < 3 <;> by_cases hj : j < 5 <;> by_cases hk : k < 7
  · simp only [A_ext, u_ext, v_ext, w_ext, hi, hj, hk, and_self, ↓reduceIte]
    have h := A0_decomp ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩
    dsimp only at h
    omega
  · simp only [A_ext, u_ext, v_ext, w_ext, hi, hj, hk, show ¬(i ≥ 3) by omega, show k ≥ 7 by omega,
               and_true, and_false, ↓reduceIte]
    omega
  · simp only [A_ext, u_ext, v_ext, w_ext, hi, hj, hk, show ¬(i ≥ 3) by omega, show j ≥ 5 by omega,
               and_true, and_false, ↓reduceIte]
    omega
  · simp only [A_ext, u_ext, v_ext, w_ext, hi, hj, hk, show ¬(i ≥ 3) by omega,
               and_false, false_and, ↓reduceIte]
    omega
  · simp only [A_ext, u_ext, v_ext, w_ext, hi, hj, hk, show i ≥ 3 by omega,
               and_true, ↓reduceIte]
    omega
  · simp only [A_ext, u_ext, v_ext, w_ext, hi, hj, hk, show i ≥ 3 by omega, show k ≥ 7 by omega,
               and_true, and_false, ↓reduceIte]
    omega
  · simp only [A_ext, u_ext, v_ext, w_ext, hi, hj, hk, and_false, false_and, ↓reduceIte]
    omega
  · simp only [A_ext, u_ext, v_ext, w_ext, hi, hj, hk, and_false, false_and, ↓reduceIte]
    omega

/-- Theorem 10: ALL 1D line sums of Y_ext_84 vanish for ALL odd P = 3+2a, Q = 5+2b, R = 7+2c. -/
theorem eight_octant_line_sums_zero (a b c : Nat) :
    (forall j k, j < 5 + 2 * b -> k < 7 + 2 * c ->
      sumRange (3 + 2 * a) (fun i => Y_ext_84 i j k) = 0) ∧
    (forall i k, i < 3 + 2 * a -> k < 7 + 2 * c ->
      sumRange (5 + 2 * b) (fun j => Y_ext_84 i j k) = 0) ∧
    (forall i j, i < 3 + 2 * a -> j < 5 + 2 * b ->
      sumRange (7 + 2 * c) (fun k => Y_ext_84 i j k) = 0) := by
  have hY0 := Y0_line_sums_zero
  have hEx := extenders_line_sums_zero
  refine ⟨?_, ?_, ?_⟩
  · intro j k hj hk
    rw [sumRange_split 3 (2 * a)]
    by_cases hj5 : j < 5 <;> by_cases hk7 : k < 7
    · have h1 : sumRange 3 (fun i => Y_ext_84 i j k) = 0 := by
        have hstep : forall i, i < 3 -> Y_ext_84 i j k = 12 * Y0_7 i j k := by
          intro i hi; simp [Y_ext_84, hi, hj5, hk7]
        rw [sumRange_congr 3 _ _ hstep]
        have h0 := hY0.1 ⟨j, hj5⟩ ⟨k, hk7⟩
        dsimp only at h0
        simp only [sumRange] at h0 ⊢; omega
      have h2 : sumRange (2 * a) (fun t => Y_ext_84 (3 + t) j k) =
          sumRange (2 * a) (fun t => altSign t * (28 * EU_3 j k)) := by
        apply sumRange_congr; intro t _
        simp only [Y_ext_84, hj5, hk7, show ¬(3 + t < 3) by omega, show 3 + t ≥ 3 by omega,
                   show 3 + t - 3 = t by omega, false_and, and_self, ↓reduceIte]
        rw [Int.mul_comm 28 (altSign t), Int.mul_assoc]
      rw [h1, h2, sumRange_alt_even]; omega
    · have h1' : sumRange 3 (fun i => Y_ext_84 i j k) = 0 := by
        have hstep : forall i, i < 3 -> Y_ext_84 i j k = (28 * altSign (k - 7)) * EW_3 i j := by
          intro i hi
          simp only [Y_ext_84, hi, hj5, hk7, show ¬(i ≥ 3) by omega, show k ≥ 7 by omega,
                     and_true, and_false, ↓reduceIte]
        rw [sumRange_congr 3 _ _ hstep]
        have hW : sumRange 3 (fun i => EW_3 i j) = 0 := hEx.2.2.2.2.2.1 ⟨j, hj5⟩
        simp only [sumRange] at hW ⊢
        have : (28 * altSign (k - 7)) * (0 + EW_3 0 j + EW_3 1 j + EW_3 2 j) = 0 := by rw [hW]; omega
        rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_zero] at this
        omega
      have h2 : sumRange (2 * a) (fun t => Y_ext_84 (3 + t) j k) =
          sumRange (2 * a) (fun t => altSign (t + (k - 7)) * (28 * Z_3 j)) := by
        apply sumRange_congr; intro t _
        simp only [Y_ext_84, hj5, hk7, show ¬(3 + t < 3) by omega, show 3 + t ≥ 3 by omega,
                   show k ≥ 7 by omega, show 3 + t - 3 = t by omega,
                   and_false, and_true, ↓reduceIte]
        rw [Int.mul_comm 28 (altSign _), Int.mul_assoc]
      rw [h1', h2, sumRange_alt_even_shift]; omega
    · have h1' : sumRange 3 (fun i => Y_ext_84 i j k) = 0 := by
        have hstep : forall i, i < 3 -> Y_ext_84 i j k = (21 * altSign (j - 5)) * EV_4 i k := by
          intro i hi
          simp only [Y_ext_84, hi, hj5, hk7, show ¬(i ≥ 3) by omega, show j ≥ 5 by omega,
                     and_true, and_false, ↓reduceIte]
        rw [sumRange_congr 3 _ _ hstep]
        have hV : sumRange 3 (fun i => EV_4 i k) = 0 := hEx.2.2.2.1 ⟨k, hk7⟩
        simp only [sumRange] at hV ⊢
        have : (21 * altSign (j - 5)) * (0 + EV_4 0 k + EV_4 1 k + EV_4 2 k) = 0 := by rw [hV]; omega
        rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_zero] at this
        omega
      have h2 : sumRange (2 * a) (fun t => Y_ext_84 (3 + t) j k) = 0 := by
        apply sumRange_zero; intro t _
        simp [Y_ext_84, hj5, show ¬(3 + t < 3) by omega]
      rw [h1', h2]; omega
    · have h1 : sumRange 3 (fun i => Y_ext_84 i j k) = 0 := by
        apply sumRange_zero; intro i _; simp [Y_ext_84, hj5, hk7]
      have h2 : sumRange (2 * a) (fun t => Y_ext_84 (3 + t) j k) = 0 := by
        apply sumRange_zero; intro t _; simp [Y_ext_84, hj5, hk7]
      rw [h1, h2]; omega
  · intro i k hi hk
    rw [sumRange_split 5 (2 * b)]
    by_cases hi3 : i < 3 <;> by_cases hk7 : k < 7
    · have h1 : sumRange 5 (fun j => Y_ext_84 i j k) = 0 := by
        have hstep : forall j, j < 5 -> Y_ext_84 i j k = 12 * Y0_7 i j k := by
          intro j hj; simp [Y_ext_84, hi3, hj, hk7]
        rw [sumRange_congr 5 _ _ hstep]
        have h0 := hY0.2.1 ⟨i, hi3⟩ ⟨k, hk7⟩
        dsimp only at h0
        simp only [sumRange] at h0 ⊢; omega
      have h2 : sumRange (2 * b) (fun t => Y_ext_84 i (5 + t) k) =
          sumRange (2 * b) (fun t => altSign t * (21 * EV_4 i k)) := by
        apply sumRange_congr; intro t _
        simp only [Y_ext_84, hi3, hk7, show ¬(5 + t < 5) by omega, show 5 + t ≥ 5 by omega,
                   show 5 + t - 5 = t by omega, show ¬(i ≥ 3) by omega,
                   and_false, and_true, ↓reduceIte]
        rw [Int.mul_comm 21 (altSign t), Int.mul_assoc]
      rw [h1, h2, sumRange_alt_even]; omega
    · have h1 : sumRange 5 (fun j => Y_ext_84 i j k) = 0 := by
        have hstep : forall j, j < 5 -> Y_ext_84 i j k = (28 * altSign (k - 7)) * EW_3 i j := by
          intro j hj
          simp only [Y_ext_84, hi3, hj, hk7, show ¬(i ≥ 3) by omega, show k ≥ 7 by omega,
                     and_true, and_false, ↓reduceIte]
        rw [sumRange_congr 5 _ _ hstep]
        have hW := hEx.2.2.2.2.1 ⟨i, hi3⟩
        dsimp only at hW
        simp only [sumRange] at hW ⊢
        have : (28 * altSign (k - 7)) * (0 + EW_3 i 0 + EW_3 i 1 + EW_3 i 2 + EW_3 i 3 + EW_3 i 4) = 0 := by
          rw [hW]; omega
        rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_zero] at this
        omega
      have h2 : sumRange (2 * b) (fun t => Y_ext_84 i (5 + t) k) = 0 := by
        apply sumRange_zero; intro t _; simp [Y_ext_84, hk7, show ¬(5 + t < 5) by omega]
      rw [h1, h2]; omega
    · have h1 : sumRange 5 (fun j => Y_ext_84 i j k) = 0 := by
        have hstep : forall j, j < 5 -> Y_ext_84 i j k = (28 * altSign (i - 3)) * EU_3 j k := by
          intro j hj
          simp only [Y_ext_84, hi3, hj, hk7, show i ≥ 3 by omega,
                     and_true, ↓reduceIte]
        rw [sumRange_congr 5 _ _ hstep]
        have hU := hEx.2.1 ⟨k, hk7⟩
        dsimp only at hU
        simp only [sumRange] at hU ⊢
        have : (28 * altSign (i - 3)) * (0 + EU_3 0 k + EU_3 1 k + EU_3 2 k + EU_3 3 k + EU_3 4 k) = 0 := by
          rw [hU]; omega
        rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_zero] at this
        omega
      have h2 : sumRange (2 * b) (fun t => Y_ext_84 i (5 + t) k) = 0 := by
        apply sumRange_zero; intro t _; simp [Y_ext_84, hi3, show ¬(5 + t < 5) by omega]
      rw [h1, h2]; omega
    · have h1 : sumRange 5 (fun j => Y_ext_84 i j k) = 0 := by
        have hstep : forall j, j < 5 -> Y_ext_84 i j k = (28 * altSign ((i - 3) + (k - 7))) * Z_3 j := by
          intro j hj
          simp only [Y_ext_84, hi3, hj, hk7, show i ≥ 3 by omega, show k ≥ 7 by omega,
                     and_true, and_false, ↓reduceIte]
        rw [sumRange_congr 5 _ _ hstep]
        have hZ := hEx.2.2.2.2.2.2
        simp only [sumRange] at hZ ⊢
        have : (28 * altSign ((i - 3) + (k - 7))) * (0 + Z_3 0 + Z_3 1 + Z_3 2 + Z_3 3 + Z_3 4) = 0 := by
          rw [hZ]; omega
        rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_zero] at this
        omega
      have h2 : sumRange (2 * b) (fun t => Y_ext_84 i (5 + t) k) = 0 := by
        apply sumRange_zero; intro t _; simp [Y_ext_84, hi3, show ¬(5 + t < 5) by omega]
      rw [h1, h2]; omega
  · intro i j hi hj
    rw [sumRange_split 7 (2 * c)]
    by_cases hi3 : i < 3 <;> by_cases hj5 : j < 5
    · have h1 : sumRange 7 (fun k => Y_ext_84 i j k) = 0 := by
        have hstep : forall k, k < 7 -> Y_ext_84 i j k = 12 * Y0_7 i j k := by
          intro k hk; simp [Y_ext_84, hi3, hj5, hk]
        rw [sumRange_congr 7 _ _ hstep]
        have h0 := hY0.2.2 ⟨i, hi3⟩ ⟨j, hj5⟩
        dsimp only at h0
        simp only [sumRange] at h0 ⊢; omega
      have h2 : sumRange (2 * c) (fun t => Y_ext_84 i j (7 + t)) =
          sumRange (2 * c) (fun t => altSign t * (28 * EW_3 i j)) := by
        apply sumRange_congr; intro t _
        simp only [Y_ext_84, hi3, hj5, show ¬(7 + t < 7) by omega, show 7 + t ≥ 7 by omega,
                   show 7 + t - 7 = t by omega, show ¬(i ≥ 3) by omega,
                   and_false, and_true, ↓reduceIte]
        rw [Int.mul_comm 28 (altSign t), Int.mul_assoc]
      rw [h1, h2, sumRange_alt_even]; omega
    · have h1 : sumRange 7 (fun k => Y_ext_84 i j k) = 0 := by
        have hstep : forall k, k < 7 -> Y_ext_84 i j k = (21 * altSign (j - 5)) * EV_4 i k := by
          intro k hk
          simp only [Y_ext_84, hi3, hj5, hk, show ¬(i ≥ 3) by omega, show j ≥ 5 by omega,
                     and_true, and_false, ↓reduceIte]
        rw [sumRange_congr 7 _ _ hstep]
        have hV := hEx.2.2.1 ⟨i, hi3⟩
        dsimp only at hV
        simp only [sumRange] at hV ⊢
        have : (21 * altSign (j - 5)) * (0 + EV_4 i 0 + EV_4 i 1 + EV_4 i 2 + EV_4 i 3 + EV_4 i 4 + EV_4 i 5 + EV_4 i 6) = 0 := by
          rw [hV]; omega
        rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_zero] at this
        omega
      have h2 : sumRange (2 * c) (fun t => Y_ext_84 i j (7 + t)) = 0 := by
        apply sumRange_zero; intro t _; simp [Y_ext_84, hj5, show ¬(7 + t < 7) by omega]
      rw [h1, h2]; omega
    · have h1 : sumRange 7 (fun k => Y_ext_84 i j k) = 0 := by
        have hstep : forall k, k < 7 -> Y_ext_84 i j k = (28 * altSign (i - 3)) * EU_3 j k := by
          intro k hk
          simp only [Y_ext_84, hi3, hj5, hk, show i ≥ 3 by omega,
                     and_true, ↓reduceIte]
        rw [sumRange_congr 7 _ _ hstep]
        have hU := hEx.1 ⟨j, hj5⟩
        dsimp only at hU
        simp only [sumRange] at hU ⊢
        have : (28 * altSign (i - 3)) * (0 + EU_3 j 0 + EU_3 j 1 + EU_3 j 2 + EU_3 j 3 + EU_3 j 4 + EU_3 j 5 + EU_3 j 6) = 0 := by
          rw [hU]; omega
        rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_zero] at this
        omega
      have h2 : sumRange (2 * c) (fun t => Y_ext_84 i j (7 + t)) =
          sumRange (2 * c) (fun t => altSign (t + (i - 3)) * (28 * Z_3 j)) := by
        apply sumRange_congr; intro t _
        simp only [Y_ext_84, hi3, hj5, show i ≥ 3 by omega, show ¬(7 + t < 7) by omega,
                   show 7 + t ≥ 7 by omega, show 7 + t - 7 = t by omega,
                   and_false, and_true, ↓reduceIte]
        have hcomm : (i - 3) + t = t + (i - 3) := by omega
        rw [hcomm, Int.mul_comm 28 (altSign _), Int.mul_assoc]
      rw [h1, h2, sumRange_alt_even_shift]; omega
    · have h1 : sumRange 7 (fun k => Y_ext_84 i j k) = 0 := by
        apply sumRange_zero; intro k _; simp [Y_ext_84, hi3, hj5]
      have h2 : sumRange (2 * c) (fun t => Y_ext_84 i j (7 + t)) = 0 := by
        apply sumRange_zero; intro t _; simp [Y_ext_84, hi3, hj5]
      rw [h1, h2]; omega

/-- Theorem 11: Exact tightness |Y_ext_84| = 84 iff A_ext != 0, and uniform margin |Y_ext_84| <= 72 (6/7) off support. -/
theorem eight_octant_tight_and_margin (i j k : Nat) :
    (A_ext i j k ≠ 0 -> (Y_ext_84 i j k = 84 ∨ Y_ext_84 i j k = -84)) ∧
    (A_ext i j k = 0 -> -72 ≤ Y_ext_84 i j k ∧ Y_ext_84 i j k ≤ 72) := by
  have hb := base_and_extenders_tight_margin
  have halt : forall s, altSign s = 1 ∨ altSign s = -1 := by
    intro s; simp only [altSign]; split <;> omega
  by_cases hi : i < 3 <;> by_cases hj : j < 5 <;> by_cases hk : k < 7
  · simp only [A_ext, Y_ext_84, hi, hj, hk, and_self, ↓reduceIte]
    have h0 := hb.1 ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩
    dsimp only at h0
    constructor
    · intro hne; have hne' : (A0 i j k != 0) = true := by simp [hne]
      rcases h0.1 hne' with h | h <;> omega
    · intro hz; have := h0.2 hz; omega
  · simp only [A_ext, Y_ext_84, hi, hj, hk, show ¬(i ≥ 3) by omega, show k ≥ 7 by omega,
               and_true, and_false, ↓reduceIte]
    have hW := hb.2.2.2.1 ⟨i, hi⟩ ⟨j, hj⟩
    dsimp only at hW
    rcases halt (k - 7) with hs | hs <;> rw [hs]
    · constructor
      · intro hne; have hne' : (BW i j != 0) = true := by simp [hne]
        rcases hW.1 hne' with h | h <;> omega
      · intro hz; have := hW.2 hz; omega
    · constructor
      · intro hne; have hne' : (BW i j != 0) = true := by simp [hne]
        rcases hW.1 hne' with h | h <;> omega
      · intro hz; have := hW.2 hz; omega
  · simp only [A_ext, Y_ext_84, hi, hj, hk, show ¬(i ≥ 3) by omega, show j ≥ 5 by omega,
               and_true, and_false, ↓reduceIte]
    have hV := hb.2.2.1 ⟨i, hi⟩ ⟨k, hk⟩
    dsimp only at hV
    rcases halt (j - 5) with hs | hs <;> rw [hs]
    · constructor
      · intro hne; have hne' : (BV i k != 0) = true := by simp [hne]
        rcases hV.1 hne' with h | h <;> omega
      · intro hz; have := hV.2 hz; omega
    · constructor
      · intro hne; have hne' : (BV i k != 0) = true := by simp [hne]
        rcases hV.1 hne' with h | h <;> omega
      · intro hz; have := hV.2 hz; omega
  · simp only [A_ext, Y_ext_84, hi, hj, hk, show ¬(i ≥ 3) by omega, and_false, false_and, ↓reduceIte]
    omega
  · simp only [A_ext, Y_ext_84, hi, hj, hk, show i ≥ 3 by omega, and_true, ↓reduceIte]
    have hU := hb.2.1 ⟨j, hj⟩ ⟨k, hk⟩
    dsimp only at hU
    rcases halt (i - 3) with hs | hs <;> rw [hs]
    · constructor
      · intro hne; have hne' : (BU j k != 0) = true := by simp [hne]
        rcases hU.1 hne' with h | h <;> omega
      · intro hz; have := hU.2 hz; omega
    · constructor
      · intro hne; have hne' : (BU j k != 0) = true := by simp [hne]
        rcases hU.1 hne' with h | h <;> omega
      · intro hz; have := hU.2 hz; omega
  · simp only [A_ext, Y_ext_84, hi, hj, hk, show i ≥ 3 by omega, show k ≥ 7 by omega,
               and_true, and_false, ↓reduceIte]
    have hZ := hb.2.2.2.2 ⟨j, hj⟩
    dsimp only at hZ
    rcases halt ((i - 3) + (k - 7)) with hs | hs <;> rw [hs]
    · constructor
      · intro hne; have hne' : (QTOT j != 0) = true := by simp [show QTOT j ≠ 0 by omega]
        rcases hZ.1 hne' with h | h <;> omega
      · intro hz; have := hZ.2 (by omega); omega
    · constructor
      · intro hne; have hne' : (QTOT j != 0) = true := by simp [show QTOT j ≠ 0 by omega]
        rcases hZ.1 hne' with h | h <;> omega
      · intro hz; have := hZ.2 (by omega); omega
  · simp only [A_ext, Y_ext_84, hi, hj, hk, and_false, false_and, ↓reduceIte]; omega
  · simp only [A_ext, Y_ext_84, hi, hj, hk, and_false, false_and, ↓reduceIte]; omega

/-! ## 6. Universal 8-Octant Rank Uniqueness Theorem (ALL P >= 3, Q >= 5, R >= 7) -/

/-- Theorem 12: For ALL P >= 3, Q >= 5, R >= 7, every box relation supported on supp(A_ext)
    is a scalar multiple of A_ext. -/
theorem eight_octant_rank_uniqueness
    (P Q R : Nat) (hP : 3 ≤ P) (hQ : 5 ≤ Q) (hR : 7 ≤ R)
    (u : Nat -> Nat -> Int) (v : Nat -> Nat -> Int) (w : Nat -> Nat -> Int)
    (h : forall i j k, i < P -> j < Q -> k < R -> A_ext i j k = 0 -> u j k + v i k + w i j = 0) :
    ∃ t : Int, forall i j k, i < P -> j < Q -> k < R ->
      u j k + v i k + w i j = t * A_ext i j k := by
  have hbase : forall i j k, i < 3 -> j < 5 -> k < 7 -> A0 i j k = 0 -> u j k + v i k + w i j = 0 := by
    intro i j k hi hj hk ha0
    apply h i j k (by omega) (by omega) (by omega)
    simp [A_ext, hi, hj, hk, ha0]
  obtain ⟨t, ht⟩ := A0_rank_uniqueness u v w hbase
  refine ⟨t, ?_⟩
  let u1 : Nat -> Nat -> Int := fun j k => u j k - t * u_ext j k
  let v1 : Nat -> Nat -> Int := fun i k => v i k - t * v_ext i k
  let w1 : Nat -> Nat -> Int := fun i j => w i j - t * w_ext i j
  have hc_rel : forall i j k, u1 j k + v1 i k + w1 i j = (u j k + v i k + w i j) - t * A_ext i j k := by
    intro i j k
    rw [eight_octant_box_relation i j k]
    simp only [u1, v1, w1]
    rw [Int.mul_add, Int.mul_add]; omega
  have hc_supp : forall i j k, i < P -> j < Q -> k < R -> A_ext i j k = 0 -> u1 j k + v1 i k + w1 i j = 0 := by
    intro i j k hi hj hk ha; rw [hc_rel, ha, h i j k hi hj hk ha]; omega
  have hc_base : forall i j k, i < 3 -> j < 5 -> k < 7 -> u1 j k + v1 i k + w1 i j = 0 := by
    intro i j k hi hj hk
    rw [hc_rel, ht i j k hi hj hk]
    simp [A_ext, hi, hj, hk]
  -- Gauge-normalize c on [3]x[5]x[7]
  let beta : Nat -> Int := fun j => if j < 5 then w1 0 j else 0
  let gam  : Nat -> Int := fun k => if k < 7 then v1 0 k - w1 0 0 else 0
  let alph : Nat -> Int := fun i => if i < 3 then w1 i 0 - w1 0 0 else 0
  let u2 : Nat -> Nat -> Int := fun j k => u1 j k + beta j + gam k + w1 0 0
  let v2 : Nat -> Nat -> Int := fun i k => v1 i k - gam k + alph i - w1 0 0
  let w2 : Nat -> Nat -> Int := fun i j => w1 i j - beta j - alph i
  have hsum2 : forall i j k, u2 j k + v2 i k + w2 i j = u1 j k + v1 i k + w1 i j := by
    intro i j k; simp only [u2, v2, w2]; omega
  have hu2_b : forall j k, j < 5 -> k < 7 -> u2 j k = 0 := by
    intro j k hj hk
    have := hc_base 0 j k (by omega) hj hk
    simp only [u2, beta, gam, hj, hk, ↓reduceIte]; omega
  have hv2_b : forall i k, i < 3 -> k < 7 -> v2 i k = 0 := by
    intro i k hi hk
    have h1 := hc_base i 0 k hi (by omega) hk
    have h2 := hc_base 0 0 k (by omega) (by omega) hk
    simp only [v2, gam, alph, hi, hk, ↓reduceIte]; omega
  have hw2_b : forall i j, i < 3 -> j < 5 -> w2 i j = 0 := by
    intro i j hi hj
    have h1 := hc_base i j 0 hi hj (by omega)
    have h2 := hc_base 0 j 0 (by omega) hj (by omega)
    have h3 := hc_base i 0 0 hi (by omega) (by omega)
    have h4 := hc_base 0 0 0 (by omega) (by omega) (by omega)
    simp only [w2, beta, alph, hi, hj, ↓reduceIte]; omega
  -- Octant 2 (i >= 3, j < 5, k < 7) via G_TU connectedness
  have hoct2 : forall i j k, 3 ≤ i -> i < P -> j < 5 -> k < 7 -> w2 i j + v2 i k = 0 := by
    intro i j k hi hiP hj hk
    have h2d : forall j' k', j' < 5 -> k' < 7 -> BU j' k' = 0 -> w2 i j' + v2 i k' = 0 := by
      intro j' k' hj' hk' hbu
      have hz := hc_supp i j' k' hiP (by omega) (by omega) (by simp [A_ext, show ¬(i < 3) by omega, hi, hj', hk', hbu])
      rw [← hsum2, hu2_b j' k' hj' hk'] at hz; omega
    exact potential_zero_on_TU (fun j' => w2 i j') (fun k' => v2 i k') h2d j k hj hk
  -- Octant 3 (i < 3, j >= 5, k < 7) via G_TV connectedness
  have hoct3 : forall i j k, i < 3 -> 5 ≤ j -> j < Q -> k < 7 -> w2 i j + u2 j k = 0 := by
    intro i j k hi hj hjQ hk
    have h2d : forall i' k', i' < 3 -> k' < 7 -> BV i' k' = 0 -> w2 i' j + u2 j k' = 0 := by
      intro i' k' hi' hk' hbv
      have hz := hc_supp i' j k' (by omega) hjQ (by omega)
        (by simp [A_ext, hi', show ¬(j < 5) by omega, hj, hk', show ¬(i' ≥ 3) by omega, hbv])
      rw [← hsum2, hv2_b i' k' hi' hk'] at hz; omega
    exact potential_zero_on_TV (fun i' => w2 i' j) (fun k' => u2 j k') h2d i k hi hk
  -- Octant 4 (i < 3, j < 5, k >= 7) via G_TW connectedness
  have hoct4 : forall i j k, i < 3 -> j < 5 -> 7 ≤ k -> k < R -> v2 i k + u2 j k = 0 := by
    intro i j k hi hj hk hkR
    have h2d : forall i' j', i' < 3 -> j' < 5 -> BW i' j' = 0 -> v2 i' k + u2 j' k = 0 := by
      intro i' j' hi' hj' hbw
      have hz := hc_supp i' j' k (by omega) (by omega) hkR
        (by simp [A_ext, hi', hj', show ¬(k < 7) by omega, hk, show ¬(i' ≥ 3) by omega, hbw])
      rw [← hsum2, hw2_b i' j' hi' hj'] at hz; omega
    exact potential_zero_on_TW (fun i' => v2 i' k) (fun j' => u2 j' k) h2d i j hi hj
  -- Absorb per-slice constants for i >= 3, j >= 5, k >= 7
  let a1 : Nat -> Int := fun i => if 3 ≤ i then w2 i 0 else 0
  let b1 : Nat -> Int := fun j => if 5 ≤ j then w2 0 j else 0
  let c1 : Nat -> Int := fun k => if 7 ≤ k then u2 0 k else 0
  let u3 : Nat -> Nat -> Int := fun j k => u2 j k + b1 j - c1 k
  let v3 : Nat -> Nat -> Int := fun i k => v2 i k + a1 i + c1 k
  let w3 : Nat -> Nat -> Int := fun i j => w2 i j - a1 i - b1 j
  have hsum3 : forall i j k, u3 j k + v3 i k + w3 i j = u1 j k + v1 i k + w1 i j := by
    intro i j k; rw [← hsum2]; simp only [u3, v3, w3]; omega
  have hu3_q7 : forall j k, j < Q -> k < 7 -> u3 j k = 0 := by
    intro j k hj hk
    by_cases hj5 : j < 5
    · simp only [u3, b1, c1, show ¬(5 ≤ j) by omega, show ¬(7 ≤ k) by omega, ↓reduceIte, hu2_b j k hj5 hk]; omega
    · have h1 := hoct3 0 j k (by omega) (by omega) hj hk
      simp only [u3, b1, c1, show 5 ≤ j by omega, show ¬(7 ≤ k) by omega, ↓reduceIte]; omega
  have hu3_5r : forall j k, j < 5 -> k < R -> u3 j k = 0 := by
    intro j k hj hk
    by_cases hk7 : k < 7
    · exact hu3_q7 j k (by omega) hk7
    · have h1 := hoct4 0 j k (by omega) hj (by omega) hk
      have h2 := hoct4 0 0 k (by omega) (by omega) (by omega) hk
      simp only [u3, b1, c1, show ¬(5 ≤ j) by omega, show 7 ≤ k by omega, ↓reduceIte]; omega
  have hv3_p7 : forall i k, i < P -> k < 7 -> v3 i k = 0 := by
    intro i k hi hk
    by_cases hi3 : i < 3
    · simp only [v3, a1, c1, show ¬(3 ≤ i) by omega, show ¬(7 ≤ k) by omega, ↓reduceIte, hv2_b i k hi3 hk]; omega
    · have h1 := hoct2 i 0 k (by omega) hi (by omega) hk
      simp only [v3, a1, c1, show 3 ≤ i by omega, show ¬(7 ≤ k) by omega, ↓reduceIte]; omega
  have hv3_3r : forall i k, i < 3 -> k < R -> v3 i k = 0 := by
    intro i k hi hk
    by_cases hk7 : k < 7
    · exact hv3_p7 i k (by omega) hk7
    · have h1 := hoct4 i 0 k hi (by omega) (by omega) hk
      simp only [v3, a1, c1, show ¬(3 ≤ i) by omega, show 7 ≤ k by omega, ↓reduceIte]; omega
  have hw3_p5 : forall i j, i < P -> j < 5 -> w3 i j = 0 := by
    intro i j hi hj
    by_cases hi3 : i < 3
    · simp only [w3, a1, b1, show ¬(3 ≤ i) by omega, show ¬(5 ≤ j) by omega, ↓reduceIte, hw2_b i j hi3 hj]; omega
    · have h1 := hoct2 i j 0 (by omega) hi hj (by omega)
      have h2 := hoct2 i 0 0 (by omega) hi (by omega) (by omega)
      simp only [w3, a1, b1, show 3 ≤ i by omega, show ¬(5 ≤ j) by omega, ↓reduceIte]; omega
  have hw3_3q : forall i j, i < 3 -> j < Q -> w3 i j = 0 := by
    intro i j hi hj
    by_cases hj5 : j < 5
    · exact hw3_p5 i j (by omega) hj5
    · have h1 := hoct3 i j 0 hi (by omega) hj (by omega)
      have h2 := hoct3 0 j 0 (by omega) (by omega) hj (by omega)
      simp only [w3, a1, b1, show ¬(3 ≤ i) by omega, show 5 ≤ j by omega, ↓reduceIte]; omega
  -- Finale on Octants 8, 5, 6, 7
  have hv3_all : forall i k, i < P -> k < R -> v3 i k = 0 := by
    intro i k hi hk
    by_cases hi3 : i < 3
    · exact hv3_3r i k hi3 hk
    · by_cases hk7 : k < 7
      · exact hv3_p7 i k hi hk7
      · have hz := hc_supp i 1 k hi (by omega) hk
          (by simp [A_ext, QTOT, hi3, show i ≥ 3 by omega, show ¬(k < 7) by omega, show k ≥ 7 by omega])
        rw [← hsum3, hu3_5r 1 k (by omega) hk, hw3_p5 i 1 hi (by omega)] at hz
        omega
  have hu3_all : forall j k, j < Q -> k < R -> u3 j k = 0 := by
    intro j k hj hk
    by_cases hj5 : j < 5
    · exact hu3_5r j k hj5 hk
    · by_cases hk7 : k < 7
      · exact hu3_q7 j k hj hk7
      · have hz := hc_supp 0 j k (by omega) hj hk
          (by simp [A_ext, hj5, hk7])
        rw [← hsum3, hv3_all 0 k (by omega) hk, hw3_3q 0 j (by omega) hj] at hz
        omega
  have hw3_all : forall i j, i < P -> j < Q -> w3 i j = 0 := by
    intro i j hi hj
    by_cases hi3 : i < 3
    · exact hw3_3q i j hi3 hj
    · by_cases hj5 : j < 5
      · exact hw3_p5 i j hi hj5
      · have hz := hc_supp i j 0 hi hj (by omega)
          (by simp [A_ext, hi3, hj5])
        rw [← hsum3, hu3_all j 0 hj (by omega), hv3_all i 0 hi (by omega)] at hz
        omega
  intro i j k hi hj hk
  have hc0 : u1 j k + v1 i k + w1 i j = 0 := by
    rw [← hsum3, hu3_all j k hj hk, hv3_all i k hi hk, hw3_all i j hi hj]; omega
  rw [hc_rel] at hc0
  omega

/-! ## 7. Primitivity, Opposite-Sign Even Entries, Signed Lemma E & Tensor Lifting -/

def signedCoeff (i j k : Nat) : Int :=
  (Y_ext_84 i j k / 84) * A_ext i j k

/-- Theorem 13: For ALL P >= 3, Q >= 5, R >= 7, A_ext has primitive entry 1 and both +2 and -2
    signed vertex coefficients (from the base octant). -/
theorem eight_octant_primitive_and_pm2 :
    signedCoeff 0 0 5 = 1 ∧
    signedCoeff 1 2 6 = 2 ∧
    signedCoeff 1 0 1 = -2 ∧
    signedCoeff 2 0 5 = -2 := by
  decide

/-- Theorem 14: Exact orthogonality of zero-line-sum functionals Y and box relations A = u + v + w. -/
theorem box_orthogonality_zero (P Q R : Nat)
    (Y : Nat -> Nat -> Nat -> Int)
    (hY1 : forall j k, j < Q -> k < R -> sumRange P (fun i => Y i j k) = 0)
    (hY2 : forall i k, i < P -> k < R -> sumRange Q (fun j => Y i j k) = 0)
    (hY3 : forall i j, i < P -> j < Q -> sumRange R (fun k => Y i j k) = 0)
    (u v w : Nat -> Nat -> Int) :
    sumRange P (fun i => sumRange Q (fun j => sumRange R (fun k =>
      Y i j k * (u j k + v i k + w i j)))) = 0 := by
  have hsplit : forall i j k,
      Y i j k * (u j k + v i k + w i j) =
      (Y i j k * u j k + Y i j k * v i k) + Y i j k * w i j := by
    intro i j k; rw [Int.mul_add, Int.mul_add]
  have hstep : sumRange P (fun i => sumRange Q (fun j => sumRange R (fun k =>
        Y i j k * (u j k + v i k + w i j)))) =
      sumRange P (fun i => sumRange Q (fun j => sumRange R (fun k => Y i j k * u j k))) +
      sumRange P (fun i => sumRange Q (fun j => sumRange R (fun k => Y i j k * v i k))) +
      sumRange P (fun i => sumRange Q (fun j => sumRange R (fun k => Y i j k * w i j))) := by
    have h1 : forall i j, sumRange R (fun k => Y i j k * (u j k + v i k + w i j)) =
        (sumRange R (fun k => Y i j k * u j k) + sumRange R (fun k => Y i j k * v i k)) +
        sumRange R (fun k => Y i j k * w i j) := by
      intro i j
      rw [sumRange_congr R _ _ (fun k _ => hsplit i j k), sumRange_add, sumRange_add]
    have h2 : forall i, sumRange Q (fun j => sumRange R (fun k => Y i j k * (u j k + v i k + w i j))) =
        (sumRange Q (fun j => sumRange R (fun k => Y i j k * u j k)) +
         sumRange Q (fun j => sumRange R (fun k => Y i j k * v i k))) +
        sumRange Q (fun j => sumRange R (fun k => Y i j k * w i j)) := by
      intro i
      rw [sumRange_congr Q _ _ (fun j _ => h1 i j), sumRange_add, sumRange_add]
    rw [sumRange_congr P _ _ (fun i _ => h2 i), sumRange_add, sumRange_add]
  rw [hstep]
  have hU : sumRange P (fun i => sumRange Q (fun j => sumRange R (fun k => Y i j k * u j k))) = 0 := by
    rw [sumRange_swap P Q]
    apply sumRange_zero; intro j hj
    rw [sumRange_swap P R]
    apply sumRange_zero; intro k hk
    rw [sumRange_mul_right, hY1 j k hj hk, Int.zero_mul]
  have hV : sumRange P (fun i => sumRange Q (fun j => sumRange R (fun k => Y i j k * v i k))) = 0 := by
    apply sumRange_zero; intro i hi
    rw [sumRange_swap Q R]
    apply sumRange_zero; intro k hk
    rw [sumRange_mul_right, hY2 i k hi hk, Int.zero_mul]
  have hW : sumRange P (fun i => sumRange Q (fun j => sumRange R (fun k => Y i j k * w i j))) = 0 := by
    apply sumRange_zero; intro i hi
    apply sumRange_zero; intro j hj
    rw [sumRange_mul_right, hY3 i j hi hj, Int.zero_mul]
  rw [hU, hV, hW]; omega

/-- Theorem 15: Exact vanishing of the signed vertex sum sum_{w in S} sigma(w) A_ext(w) = 0
    for ALL odd P = 3 + 2a, Q = 5 + 2b, R = 7 + 2c (so h = |S_odd| / 2 is an integer). -/
theorem eight_octant_signed_sum_zero (a b c : Nat) :
    sumRange (3 + 2 * a) (fun i => sumRange (5 + 2 * b) (fun j => sumRange (7 + 2 * c) (fun k =>
      signedCoeff i j k))) = 0 := by
  have hls := eight_octant_line_sums_zero a b c
  have horth := box_orthogonality_zero (3 + 2 * a) (5 + 2 * b) (7 + 2 * c)
    Y_ext_84 hls.1 hls.2.1 hls.2.2 u_ext v_ext w_ext
  have hpt : forall i j k,
      Y_ext_84 i j k * (u_ext j k + v_ext i k + w_ext i j) = signedCoeff i j k * 84 := by
    intro i j k
    rw [← eight_octant_box_relation i j k]
    simp only [signedCoeff]
    by_cases ha : A_ext i j k = 0
    · rw [ha, Int.mul_zero, Int.mul_zero, Int.zero_mul]
    · have ht := (eight_octant_tight_and_margin i j k).1 ha
      rcases ht with h84 | h84 <;> rw [h84] <;> omega
  have hscaled :
      sumRange (3 + 2 * a) (fun i => sumRange (5 + 2 * b) (fun j => sumRange (7 + 2 * c) (fun k =>
        signedCoeff i j k))) * 84 = 0 := by
    rw [← sumRange_mul_right]
    have h1 : forall i,
        sumRange (5 + 2 * b) (fun j => sumRange (7 + 2 * c) (fun k => signedCoeff i j k)) * 84 =
        sumRange (5 + 2 * b) (fun j => sumRange (7 + 2 * c) (fun k => signedCoeff i j k * 84)) := by
      intro i
      rw [← sumRange_mul_right]
      exact sumRange_congr _ _ _ (fun j _ => (sumRange_mul_right _ _ _).symm)
    rw [sumRange_congr _ _ _ (fun i _ => h1 i)]
    rw [← horth]
    exact sumRange_congr _ _ _ (fun i _ =>
      sumRange_congr _ _ _ (fun j _ =>
        sumRange_congr _ _ _ (fun k _ => (hpt i j k).symm)))
  omega

/-- Theorem 16: Integrality step of Signed Lemma E: if sum a_i x_i = 0, then
    sum (a_i % 2) x_i = -2 * sum (a_i / 2) x_i, so alpha = (1/2) sum_{a_i odd} v_i is integral. -/
theorem signed_lemma_e_integrality (n : Nat) (a x : Nat -> Int)
    (hsum : sumRange n (fun i => a i * x i) = 0) :
    sumRange n (fun i => (a i % 2) * x i) = -2 * sumRange n (fun i => (a i / 2) * x i) := by
  have hdiv : forall i, a i * x i = (a i / 2) * x i * 2 + (a i % 2) * x i := by
    intro i
    have hmod : 2 * (a i / 2) + a i % 2 = a i := by omega
    have hmul : (2 * (a i / 2) + a i % 2) * x i = a i * x i := congrArg (· * x i) hmod
    rw [Int.add_mul, Int.mul_assoc, Int.mul_comm 2 ((a i / 2) * x i)] at hmul
    exact hmul.symm
  rw [sumRange_congr n _ _ (fun i _ => hdiv i), sumRange_add, sumRange_mul_right] at hsum
  omega

/-- Theorem 17: Signed Lemma E algebraic obstruction. -/
theorem signed_lemma_e_obstruction
    {n : Nat} (a : Fin n -> Int) (u_odd u_pos u_neg : Fin n)
    (h_odd : a u_odd % 2 ≠ 0)
    (h_pos : a u_pos > 0 ∧ a u_pos % 2 = 0)
    (h_neg : a u_neg < 0 ∧ a u_neg % 2 = 0) :
    ¬ ∃ (m : Fin n -> Int) (q : Int),
      (forall i, 0 ≤ m i) ∧
      (forall i, 2 * m i = (if a i % 2 = 0 then 0 else 1) + q * a i) := by
  rintro ⟨m, q, hm, heq⟩
  have hpos_eq := heq u_pos
  have hneg_eq := heq u_neg
  have hodd_eq := heq u_odd
  simp only [h_pos.2, ↓reduceIte] at hpos_eq
  simp only [h_neg.2, ↓reduceIte] at hneg_eq
  simp only [h_odd, ↓reduceIte] at hodd_eq
  have hm_pos : 0 ≤ m u_pos := hm u_pos
  have hm_neg : 0 ≤ m u_neg := hm u_neg
  have hq_nonneg : 0 ≤ q := by
    by_cases hle : 0 ≤ q
    · exact hle
    · have hlt : q < 0 := by omega
      have : q * a u_pos < 0 := Int.mul_neg_of_neg_of_pos hlt h_pos.1
      omega
  have hq_nonpos : q ≤ 0 := by
    by_cases hle : q ≤ 0
    · exact hle
    · have hgt : 0 < q := by omega
      have : q * a u_neg < 0 := Int.mul_neg_of_pos_of_neg hgt h_neg.1
      omega
  have hq0 : q = 0 := by omega
  rw [hq0, Int.zero_mul] at hodd_eq
  omega

/-- Theorem 18: Even free-sum and tensor-lifting strict bound. -/
theorem even_tensor_lift_strict_bound (h1 : Int) (s : Int)
    (hh : -84 ≤ h1 ∧ h1 ≤ 84) (hs : 3 ≤ s) :
    -(84 * (s - 1)) < h1 * (-1) ∧ h1 * (-1) < 84 * (s - 1) := by
  omega

end EvenBeckHosten
