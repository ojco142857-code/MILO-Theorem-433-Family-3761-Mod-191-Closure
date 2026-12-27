import Teorema433CierreCGe3Familia3761Mod191

namespace MILO.Teorema433Verificado

open MILO.Codigo05.Bloque1

def gconj {s : ℕ} (z : GZ s) : GZ s := (z.1, -z.2)

def gpow {s : ℕ} (z : GZ s) : ℕ → GZ s
  | 0 => (1, 0)
  | n + 1 => gm (gpow z n) z

private lemma gm_assoc {s : ℕ} (x y z : GZ s) : gm (gm x y) z = gm x (gm y z) := by
  ext <;> dsimp [gm] <;> ring

private lemma gm_one_left {s : ℕ} (z : GZ s) : gm (1, 0) z = z := by
  ext <;> dsimp [gm] <;> ring

private lemma gm_neg_one_left {s : ℕ} (z : GZ s) : gm (-1, 0) z = (-z.1, -z.2) := by
  ext <;> dsimp [gm] <;> ring

private lemma gpow_add {s : ℕ} (z : GZ s) (m n : ℕ) : gpow z (m + n) = gm (gpow z m) (gpow z n) := by
  induction n with
  | zero =>
    rw [Nat.add_zero]
    ext <;> dsimp [gpow, gm] <;> ring
  | succ n ih =>
    rw [Nat.add_succ, gpow, gpow, ih, gm_assoc]

/-- **Motor 1:** Puente gaussiano exacto en `F_191[i]` para `r = 3761 = 25^2 + 56^2` (primo),
    `5 = 1^2 + 2^2` y `17 = 1^2 + 4^2`: normalización de cuartas potencias, norma unitaria
    en `S^1(F_191)` y generación exacta de las `32` entradas de `fila3761` desde
    `h5^a * h17^{±1} * h3761^{±1}`. -/
theorem puente_gaussiano_y_tabla_3761_433 :
    (Nat.Prime 3761 ∧ Nat.Prime 191 ∧ 25 ^ 2 + 56 ^ 2 = 3761 ∧ 1 ^ 2 + 2 ^ 2 = 5 ∧ 1 ^ 2 + 4 ^ 2 = 17) ∧
    (gm h5_191 (25, 0) = gpow (1, 2) 4 ∧
     gm h17_191 (289, 0) = gpow (1, 4) 4 ∧
     gm h3761_191 ((3761 : ZMod 191) ^ 2, 0) = gpow (25, 56) 4) ∧
    (gm h5_191 (gconj h5_191) = (1, 0) ∧
     gm h17_191 (gconj h17_191) = (1, 0) ∧
     gm h3761_191 (gconj h3761_191) = (1, 0)) ∧
    (∀ a : Fin 8, ∀ idx : Fin 4,
      let u := if idx.val < 2 then h17_191 else gconj h17_191
      let v := if idx.val % 2 = 0 then h3761_191 else gconj h3761_191
      (gm (gpow h5_191 a.val) (gm u v)).2 = fila3761 a idx) := by
  refine ⟨by norm_num, by decide, by decide, by decide⟩

/-- **Motor 2:** Orden multiplicativo exacto `16` de `h5 = (15, 106)` en `S^1(F_191)`,
    antípoda `h5^8 = (-1, 0)`, y ley antipodal universal `h5^(a + 8) = -h5^a` para todo `a : ℕ`. -/
theorem orden_16_y_simetria_antipodal_h5_433 :
    (gpow h5_191 8 = (-1, 0) ∧ gpow h5_191 16 = (1, 0) ∧
     ∀ d : Fin 16, 0 < d.val → gpow h5_191 d.val ≠ (1, 0)) ∧
    (∀ a : ℕ, gpow h5_191 (a + 8) = (-(gpow h5_191 a).1, -(gpow h5_191 a).2)) := by
  have h8 : gpow h5_191 8 = (-1, 0) := by decide
  refine ⟨⟨h8, by decide, by decide⟩, ?_⟩
  intro a
  rw [Nat.add_comm, gpow_add, h8, gm_neg_one_left]

/-- **Motor 3:** Extensión periódica del Teorema `#433` a todo exponente natural `a : ℕ`
    (absorbiendo el signo antipodal `(-1)^(a / 8)` en `(s1, s2, s3)`). -/
theorem extension_periodica_todo_a_433
    (a : ℕ) (i j l : Fin 4) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (s1 s2 s3 : Bool) (d : ZMod 191) :
    let a' : Fin 8 := ⟨a % 8, Nat.mod_lt a (by decide)⟩
    let v1 : ZMod 191 := (if s1 then 1 else -1) * fila3761 a' i
    let v2 : ZMod 191 := (if s2 then 1 else -1) * fila3761 a' j
    let v3 : ZMod 191 := (if s3 then 1 else -1) * fila3761 a' l
    ¬ (v2 = v1 - d ∧ v3 = v1 + d) ∧
    ¬ (v2 = d - v1 ∧ v3 = d + v1) ∧
    ¬ (d = v2 - v1 ∧ v3 = v2 + v1) ∧
    ¬ (v3 = v2 - v1 ∧ d = v2 + v1) :=
  cierre_c_ge_3_familia_3761_mod191 ⟨a % 8, Nat.mod_lt a (by decide)⟩ i j l hij hil hjl s1 s2 s3 d

/-- **Motor 4:** No anulación en toda la tabla (`fila3761 a idx ≠ 0`), simetría antipodal en `a = 0`
    (`fila3761 0 (3 - idx) = -fila3761 0 idx`) y simetría palindrómica exacta para `1 ≤ a ≤ 7`
    (`fila3761 (8 - a) idx = fila3761 a (3 - idx)`). -/
theorem simetria_palindromica_y_no_anulacion_433 :
    (∀ a : Fin 8, ∀ idx : Fin 4, fila3761 a idx ≠ 0) ∧
    (∀ idx : Fin 4, fila3761 ⟨0, by decide⟩ ⟨3 - idx.val, by omega⟩ = -fila3761 ⟨0, by decide⟩ idx) ∧
    (∀ a : Fin 8, ∀ (_ha : 0 < a.val), ∀ idx : Fin 4,
      fila3761 ⟨8 - a.val, by omega⟩ idx = fila3761 a ⟨3 - idx.val, by omega⟩) := by
  decide

/-- **Motor 5:** Necesidad constructiva de la hipótesis de índices distintos (`i ≠ j ∧ i ≠ l ∧ j ≠ l`):
    al relajarla permitiendo `i = l = 0`, `j = 3` en `a = 4` (donde `fila3761 4 0 = fila3761 4 3 = 59`),
    la relación `v2 = v1 - d ∧ v3 = v1 + d` admite solución explícita con `d = 0` en `ZMod 191`. -/
theorem necesidad_indices_distintos_433 :
    let a4 : Fin 8 := ⟨4, by decide⟩
    let i0 : Fin 4 := ⟨0, by decide⟩
    let j3 : Fin 4 := ⟨3, by decide⟩
    fila3761 a4 i0 = 59 ∧ fila3761 a4 j3 = 59 ∧
    (fila3761 a4 j3 = fila3761 a4 i0 - (0 : ZMod 191) ∧
     fila3761 a4 i0 = fila3761 a4 i0 + (0 : ZMod 191)) := by
  decide

/-- **Teorema Maestro del paquete #433:** Síntesis unificada del Teorema `#433`
    (`cierre_c_ge_3_familia_3761_mod191`) y sus cinco motores estructurales. -/
theorem teorema_433_maestro :
    (∀ a : ℕ, ∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l → ∀ s1 s2 s3 : Bool, ∀ d : ZMod 191,
      let a' : Fin 8 := ⟨a % 8, Nat.mod_lt a (by decide)⟩
      let v1 : ZMod 191 := (if s1 then 1 else -1) * fila3761 a' i
      let v2 : ZMod 191 := (if s2 then 1 else -1) * fila3761 a' j
      let v3 : ZMod 191 := (if s3 then 1 else -1) * fila3761 a' l
      ¬ (v2 = v1 - d ∧ v3 = v1 + d) ∧
      ¬ (v2 = d - v1 ∧ v3 = d + v1) ∧
      ¬ (d = v2 - v1 ∧ v3 = v2 + v1) ∧
      ¬ (v3 = v2 - v1 ∧ d = v2 + v1)) ∧
    (gpow h5_191 8 = (-1, 0) ∧ gpow h5_191 16 = (1, 0)) ∧
    (∀ a : Fin 8, ∀ idx : Fin 4, fila3761 a idx ≠ 0) ∧
    (fila3761 ⟨4, by decide⟩ ⟨0, by decide⟩ = 59 ∧
     fila3761 ⟨4, by decide⟩ ⟨3, by decide⟩ = 59) := by
  refine ⟨extension_periodica_todo_a_433,
          ⟨orden_16_y_simetria_antipodal_h5_433.1.1, orden_16_y_simetria_antipodal_h5_433.1.2.1⟩,
          simetria_palindromica_y_no_anulacion_433.1,
          ⟨necesidad_indices_distintos_433.1, necesidad_indices_distintos_433.2.1⟩⟩

#print axioms cierre_c_ge_3_familia_3761_mod191
#print axioms puente_gaussiano_y_tabla_3761_433
#print axioms orden_16_y_simetria_antipodal_h5_433
#print axioms extension_periodica_todo_a_433
#print axioms simetria_palindromica_y_no_anulacion_433
#print axioms necesidad_indices_distintos_433
#print axioms teorema_433_maestro

end MILO.Teorema433Verificado
