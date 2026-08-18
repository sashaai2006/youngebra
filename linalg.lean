class Group (G : Type) where
  add  : G → G → G
  zero : G
  neg  : G → G
  add_assoc    : ∀ a b c : G, add (add a b) c = add a (add b c)
  add_zero     : ∀ a : G, add zero a = a
  left_add_inv : ∀ a : G, add (neg a) a = zero

instance [Group G] : Add G := ⟨Group.add⟩
instance [Group G] : Neg G := ⟨Group.neg⟩
instance [Group G] : OfNat G 0 := ⟨Group.zero⟩

class AbelianGroup (G : Type) extends Group G where
  add_comm : ∀ a b : G, a + b = b + a

class Ring (R : Type) extends AbelianGroup R where
  mul           : R → R → R
  one           : R
  mul_assoc     : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  one_mul       : ∀ a : R, mul one a = a
  mul_one       : ∀ a : R, mul a one = a
  left_distrib  : ∀ a b c : R, mul a (b + c) = mul a b + mul a c
  right_distrib : ∀ a b c : R, mul (b + c) a = mul b a + mul c a

instance [Ring R] : Mul R := ⟨Ring.mul⟩
instance [Ring R] : OfNat R 1 := ⟨Ring.one⟩

class Field (K : Type) extends Ring K where
  mul_comm     : ∀ a b : K, a * b = b * a
  inv          : K → K
  mul_inv      : ∀ a : K, a ≠ 0 → inv a * a = 1
  zero_ne_one  : (0 : K) ≠ 1

instance [Field K] : Inv K := ⟨Field.inv⟩

namespace RingLemmas

variable {R : Type} [Ring R]

theorem add_right_zero (a : R) : a + 0 = a :=
  (AbelianGroup.add_comm a 0).trans (Group.add_zero a)

theorem add_right_neg (a : R) : a + -a = 0 :=
  (AbelianGroup.add_comm a (-a)).trans (Group.left_add_inv a)

theorem add_left_cancel {a b c : R} (h : a + b = a + c) : b = c :=
  (Group.add_zero b).symm.trans <|
    (congrArg (fun t => t + b) (Group.left_add_inv a).symm).trans <|
      (Group.add_assoc (-a) a b).trans <|
        (congrArg (fun t => -a + t) h).trans <|
          (Group.add_assoc (-a) a c).symm.trans <|
            (congrArg (fun t => t + c) (Group.left_add_inv a)).trans
              (Group.add_zero c)

theorem mul_zero (a : R) : a * 0 = 0 := by
  have d : a * 0 = a * 0 + a * 0 := by
    have h := Ring.left_distrib a 0 0
    rw [add_right_zero] at h
    exact h
  exact add_left_cancel (d.symm.trans (add_right_zero (a * 0)).symm)

theorem zero_mul (a : R) : 0 * a = 0 := by
  have d : 0 * a = 0 * a + 0 * a := by
    have h := Ring.right_distrib a 0 0
    rw [add_right_zero] at h
    exact h
  exact add_left_cancel (d.symm.trans (add_right_zero (0 * a)).symm)

end RingLemmas

namespace FieldLemmas

variable {K : Type} [Field K]

theorem mul_inv_right (a : K) (h : a ≠ 0) : a * a⁻¹ = 1 :=
  (Field.mul_comm a a⁻¹).trans (Field.mul_inv a h)

end FieldLemmas

structure MathVec (n : Nat) (K : Type) [Ring K] where
  data      : List K
  length_eq : data.length = n
deriving Repr

namespace MathVec

variable {n : Nat} {K : Type} [Ring K]

def listAdd : List K → List K → List K
  | [],      _       => []
  | _ :: _,  []      => []
  | x :: xs, y :: ys => (x + y) :: listAdd xs ys

def listNeg (xs : List K) : List K :=
  xs.map (fun x => -x)

def listSmul (a : K) (xs : List K) : List K :=
  xs.map (fun x => a * x)

def listZero (m : Nat) : List K :=
  List.replicate m 0

private theorem cons_eq {α : Type} {x y : α} {xs ys : List α}
    (hx : x = y) (hxs : xs = ys) : x :: xs = y :: ys := by
  rw [hx, hxs]

theorem listAdd_length (xs ys : List K) (h : xs.length = ys.length) :
    (listAdd xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil =>
    rfl
  | cons x xs ih =>
    cases ys with
    | nil =>
      contradiction
    | cons y ys =>
      simp [listAdd]
      exact ih ys (by simpa using h)

theorem listNeg_length (xs : List K) : (listNeg xs).length = xs.length := by
  simp [listNeg]

theorem listSmul_length (a : K) (xs : List K) :
    (listSmul a xs).length = xs.length := by
  simp [listSmul]

theorem listZero_length (m : Nat) : (listZero m : List K).length = m := by
  simp [listZero]

theorem listAdd_comm (xs ys : List K) (h : xs.length = ys.length) :
    listAdd xs ys = listAdd ys xs := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      exact cons_eq (AbelianGroup.add_comm x y) (ih ys (by simpa using h))

theorem listAdd_assoc (xs ys zs : List K)
    (hxy : xs.length = ys.length) (hyz : ys.length = zs.length) :
    listAdd (listAdd xs ys) zs = listAdd xs (listAdd ys zs) := by
  induction xs generalizing ys zs with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      cases zs with
      | nil => contradiction
      | cons z zs =>
        exact cons_eq (Group.add_assoc x y z)
          (ih ys zs (by simpa using hxy) (by simpa using hyz))

theorem listAdd_zero (xs : List K) :
    listAdd (listZero xs.length) xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact cons_eq (Group.add_zero x) ih

theorem listAdd_neg (xs : List K) :
    listAdd (listNeg xs) xs = listZero xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact cons_eq (Group.left_add_inv x) ih

theorem listSmul_zero (xs : List K) : listSmul 0 xs = listZero xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact cons_eq (RingLemmas.zero_mul x) ih

theorem listSmul_one (xs : List K) : listSmul 1 xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact cons_eq (Ring.one_mul x) ih

theorem listSmul_add (a : K) (xs ys : List K) (h : xs.length = ys.length) :
    listSmul a (listAdd xs ys) = listAdd (listSmul a xs) (listSmul a ys) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      exact cons_eq (Ring.left_distrib a x y) (ih ys (by simpa using h))

theorem listAdd_smul (a b : K) (xs : List K) :
    listSmul (a + b) xs = listAdd (listSmul a xs) (listSmul b xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact cons_eq (Ring.right_distrib x a b) ih

theorem listSmul_smul (a b : K) (xs : List K) :
    listSmul a (listSmul b xs) = listSmul (a * b) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact cons_eq (Ring.mul_assoc a b x).symm ih

theorem listSmul_zero_vec (a : K) (m : Nat) :
    listSmul a (listZero m) = (listZero m : List K) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    exact cons_eq (RingLemmas.mul_zero a) ih

def add (u v : MathVec n K) : MathVec n K :=
  ⟨listAdd u.data v.data, by
    rw [listAdd_length _ _ (u.length_eq.trans v.length_eq.symm), u.length_eq]⟩

def neg (u : MathVec n K) : MathVec n K :=
  ⟨listNeg u.data, by rw [listNeg_length, u.length_eq]⟩

def zero : MathVec n K :=
  ⟨listZero n, listZero_length n⟩

def smul (a : K) (u : MathVec n K) : MathVec n K :=
  ⟨listSmul a u.data, by rw [listSmul_length, u.length_eq]⟩

instance : Add (MathVec n K) := ⟨add⟩
instance : Neg (MathVec n K) := ⟨neg⟩
instance : Zero (MathVec n K) := ⟨zero⟩
instance : SMul K (MathVec n K) := ⟨smul⟩

@[simp] theorem add_data (u v : MathVec n K) :
    (u + v).data = listAdd u.data v.data := rfl
@[simp] theorem neg_data (u : MathVec n K) : (-u).data = listNeg u.data := rfl
@[simp] theorem zero_data : (0 : MathVec n K).data = listZero n := rfl
@[simp] theorem smul_data (a : K) (u : MathVec n K) :
    (a • u).data = listSmul a u.data := rfl

theorem ext (u v : MathVec n K) (h : u.data = v.data) : u = v := by
  cases u
  cases v
  subst h
  rfl

theorem add_comm (u v : MathVec n K) : u + v = v + u := by
  apply ext
  exact listAdd_comm u.data v.data (u.length_eq.trans v.length_eq.symm)

theorem add_assoc (u v w : MathVec n K) : u + v + w = u + (v + w) := by
  apply ext
  exact listAdd_assoc u.data v.data w.data
    (u.length_eq.trans v.length_eq.symm)
    (v.length_eq.trans w.length_eq.symm)

theorem add_left_comm (u v w : MathVec n K) : u + (v + w) = v + (u + w) := by
  rw [← add_assoc, add_comm u v, add_assoc]

theorem zero_add (u : MathVec n K) : 0 + u = u := by
  apply ext
  have h := listAdd_zero u.data
  rw [u.length_eq] at h
  simpa using h

theorem add_zero (u : MathVec n K) : u + 0 = u := by
  rw [add_comm, zero_add]

theorem neg_add (u : MathVec n K) : -u + u = 0 := by
  apply ext
  have h := listAdd_neg u.data
  rw [u.length_eq] at h
  simpa using h

theorem add_neg (u : MathVec n K) : u + -u = 0 := by
  rw [add_comm, neg_add]

theorem smul_add (a : K) (u v : MathVec n K) : a • (u + v) = a • u + a • v := by
  apply ext
  exact listSmul_add a u.data v.data (u.length_eq.trans v.length_eq.symm)

theorem add_smul (a b : K) (u : MathVec n K) : (a + b) • u = a • u + b • u := by
  apply ext
  exact listAdd_smul a b u.data

theorem one_smul (u : MathVec n K) : (1 : K) • u = u := by
  apply ext
  exact listSmul_one u.data

theorem mul_smul (a b : K) (u : MathVec n K) : (a * b) • u = a • (b • u) := by
  apply ext
  simpa using (listSmul_smul a b u.data).symm

theorem zero_smul (u : MathVec n K) : (0 : K) • u = 0 := by
  apply ext
  have h := listSmul_zero u.data
  rw [u.length_eq] at h
  simpa using h

theorem smul_zero (a : K) : a • (0 : MathVec n K) = 0 := by
  apply ext
  simpa using listSmul_zero_vec a n

def coord (u : MathVec n K) (i : Nat) : K :=
  u.data[i]?.getD 0

def stdBasis (i : Fin n) : MathVec n K :=
  ⟨List.range n |>.map (fun j => if j = i.val then 1 else 0), by simp⟩

def sum : List (MathVec n K) → MathVec n K
  | []      => 0
  | v :: vs => v + sum vs

def linComb : List K → List (MathVec n K) → MathVec n K
  | [],      _       => 0
  | _,       []      => 0
  | c :: cs, v :: vs => c • v + linComb cs vs

theorem linComb_nil_left (vs : List (MathVec n K)) : linComb [] vs = 0 := rfl

theorem linComb_cons_nil (c : K) (cs : List K) :
    linComb (c :: cs) ([] : List (MathVec n K)) = 0 := rfl

theorem linComb_cons (c : K) (cs : List K) (v : MathVec n K)
    (vs : List (MathVec n K)) :
    linComb (c :: cs) (v :: vs) = c • v + linComb cs vs := rfl

theorem linComb_zero_coeffs (vs : List (MathVec n K)) :
    linComb (List.replicate vs.length (0 : K)) vs = 0 := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.length_cons, List.replicate_succ, linComb_cons, zero_smul, ih, zero_add]

theorem linComb_smul (a : K) (cs : List K) (vs : List (MathVec n K)) :
    linComb (listSmul a cs) vs = a • linComb cs vs := by
  induction cs generalizing vs with
  | nil => simp [linComb, listSmul, smul_zero]
  | cons c cs ih =>
    cases vs with
    | nil => simp [linComb, listSmul, smul_zero]
    | cons v vs =>
      have hc : listSmul a (c :: cs) = (a * c) :: listSmul a cs := rfl
      rw [hc, linComb_cons, linComb_cons, ih, smul_add, mul_smul]

theorem linComb_add (cs ds : List K) (vs : List (MathVec n K))
    (h : cs.length = ds.length) :
    linComb (listAdd cs ds) vs = linComb cs vs + linComb ds vs := by
  induction cs generalizing ds vs with
  | nil =>
    cases ds with
    | nil => simp [listAdd, linComb, zero_add]
    | cons => contradiction
  | cons c cs ih =>
    cases ds with
    | nil => contradiction
    | cons d ds =>
      cases vs with
      | nil => simp [listAdd, linComb, add_zero]
      | cons v vs =>
        have ha : listAdd (c :: cs) (d :: ds) = (c + d) :: listAdd cs ds := rfl
        have ih' := ih ds vs (by simpa using h)
        calc
          linComb (listAdd (c :: cs) (d :: ds)) (v :: vs)
              = (c + d) • v + linComb (listAdd cs ds) vs := by
                rw [ha, linComb_cons]
          _ = c • v + d • v + (linComb cs vs + linComb ds vs) := by
              rw [add_smul, ih']
          _ = c • v + (d • v + (linComb cs vs + linComb ds vs)) :=
              add_assoc _ _ _
          _ = c • v + (d • v + linComb cs vs + linComb ds vs) := by
              rw [← add_assoc (d • v)]
          _ = c • v + (linComb cs vs + d • v + linComb ds vs) := by
              rw [add_comm (d • v)]
          _ = c • v + (linComb cs vs + (d • v + linComb ds vs)) := by
              rw [add_assoc (linComb cs vs)]
          _ = c • v + linComb cs vs + (d • v + linComb ds vs) :=
              (add_assoc _ _ _).symm
          _ = linComb (c :: cs) (v :: vs) + linComb (d :: ds) (v :: vs) := by
              rw [linComb_cons, linComb_cons]

theorem linComb_one_head (v : MathVec n K) (vs : List (MathVec n K)) :
    linComb ((1 : K) :: List.replicate vs.length 0) (v :: vs) = v := by
  rw [linComb_cons, one_smul, linComb_zero_coeffs, add_zero]

def AllZero : List K → Prop
  | []      => True
  | c :: cs => c = 0 ∧ AllZero cs

def HasNonzero : List K → Prop
  | []      => False
  | c :: cs => c ≠ 0 ∨ HasNonzero cs

end MathVec
