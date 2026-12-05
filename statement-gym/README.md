# statement-gym

前四个 rep 只练「写陈述」，不练证明。**rep 5 起跨过这条线**——不是放弃 gym 的定位，而是承认
陈述层的练习已经做到头：`greedy_indep` 的第一条证明反过来检验了前几个 rep 的假设是否真的需要。
rep 6 证了 `greedy_isBase`，第一条需要数学想法（而不只是强制转换）的证明。

当前状态：20 条定理/引理，14 条已证，6 条 `sorry`；5 个定义；三个文件全部 `EXIT=0`。

存在的理由：研究纲领（根 `README.md` 第五节）认定 Phase 3 的卡点是能力方向从**读声明**换成**写声明**，
而 Phase 1/2 全程没有一次写过。所以把它提到 Phase 2 现在做——不等学会 tactic，因为写陈述不需要 tactic。

## 一条陈述的完成判据

- [ ] 编译通过，只有 `declaration uses 'sorry'` 警告
- [ ] 有效代码 ≤ 40 行（注释与 docstring 不计；总行数不设上限——docstring 是产物的一半）
- [ ] 每个自定义定义有 docstring，说清数学含义（不是复述签名）
- [ ] 附一段「为什么这样陈述，而不是那样」——这段是类型学第五类的原料

> 判据在 rep 2 时改过一次。原来写「文件 ≤ 80 行」，结果 rep 2 总行 114、代码行只有 32——
> 行数上限逼人删注释，方向反了。改为约束有效代码。
>
> rep 5 起多一条**证伪判据**：凡在 docstring 里声称「某假设多余」「某换法不改语义」，
> 要么写出那一行证明，要么标明「未验证」。主张和证据必须分开——这正是本仓审别人的标准。
>
> **rep 6 再改一次，这次改的是判据的适用范围。** 40 行是「一条陈述」的尺度，不是「一条证明」的
> 尺度：rep 6 只做了 `greedy_isBase` 一件事，却新增 **71 行**有效代码（文件从 35 → 106）。
> 若照旧执行，唯一能达标的办法是把辅助引理内联进主证明——那恰好毁掉 rep 6 的主要产出
> （把 `ite` 的 case split 关在不会重写 fold 的位置）。所以判据拆成两套：

**陈述判据（rep 1–3）**

- [ ] 有效代码 ≤ 40 行

**证明判据（rep 5 起）**

- [ ] headline 定理的**证明体** ≤ 15 代码行
- [ ] 每条辅助引理的**证明体** ≤ 15 代码行，且 docstring 说明它为什么不能内联
- [ ] 文件级不设上限——拆分会形成循环 import（步进引理必须与 `greedyStep` 同文件）

> 这条修订本身值得记下来：判据一旦脱离它校准时的活动类型，就会开始逼人做反方向的事。
> 「≤ 80 行」是这样被推翻的，「≤ 40 行」也是。和研究纲领里「读声明 → 写声明」的换挡
> 是同一个现象，只不过发生在度量上——**度量和它度量的东西必须一起换**。

## 怎么编译

```bash
bash statement-gym/check.sh statement-gym/MatroidWeight.lean
bash statement-gym/check.sh statement-gym/MatroidWeightFinite.lean   # rep 3 依赖它的 olean
bash statement-gym/check.sh statement-gym/MatroidGreedy.lean
```

原理：手工拼 `LEAN_PATH`，指向 `formal-math/isp-hilbert-spaces` 已构建好的 Mathlib 闭包
（Lean `v4.34.1` + mathlib `d13f23b7`，WSL 侧 `cache get` 过、Windows 侧源码构建过）。
`lake env lean` 在此环境返回空 `LEAN_PATH`（Lake 5 的 Windows 路径 bug），所以不能用。

脚本按文件产出 `.olean`（`lean` 默认不产），并把 gym 目录放进 `LEAN_PATH`——这是
rep 3 能 `import MatroidWeightFinite` 的原因。oleans 不入库。

## rep 1 — 加权拟阵（2026-12-05）

### API 侦察（先查再写）

| 查什么 | 结果 |
|---|---|
| `Matroid` 结构 | **有**，`Mathlib/Combinatorics/Matroid/Basic.lean:192`，含 `E / IsBase / Indep / isBase_exchange` |
| `IsBase`、`IsBasis` | **有**（`Basic.lean:37,42`） |
| greedy | **全库无**（grep 只命中 Besicovitch 与 linarith，均与拟阵无关） |
| weight / 求和 | **`Matroid/` 目录下完全没有** |
| Matroid 相关文件 | 23 个（`Basic / Circuit / Closure / Dual / Rank / Minor / Sum` 等） |

结论：地基有一半（结构、基、交换公理齐），加权整层要自己写 → 题目可做，且不是重复劳动。

### 写出的两条

1. `exists_isBase_maxWeight` —— 有限拟阵上最大权基存在。
   弱，但是贪心定理的前置。范围故意窄：只对有限**基类型** `[Fintype α]` 陈述。
2. `isMaxWeight_of_exchange` —— 单点交换不劣 ⇒ 全局最大权。
   这是贪心正确性的数学内核，且不需要定义算法。

### 写作中撞到的三件事（读的时候不会知道）

1. **`Set.toFinset` 要 `[Fintype ↑B]`，而这个实例不能从 `[Fintype α]` 自动合成。**
   Mathlib 只为 `univ / ∅ / singleton / insert / ∪ / ∩ / \ / image` 等具体形态提供实例
   （`Mathlib/Data/Set/Finite/Basic.lean:238–333`），一般子集没有。
   必须手写 `letI : Fintype B := Fintype.ofFinite B`。
   → 「陈述看起来对」和「陈述能 elaboration」是两件事。
2. **`Mathlib.Data.Real.Basic` 已弃用**（`deprecated_module since 2026-08-27`），
   新路径 `Mathlib.Basic.Real.Basic`。这是「版本漂移」死亡项的一个真实样本，
   而且是在 pin 住的版本内部发生的重命名——pin 不能免疫 API 迁移。
3. **`∑ x in s` 语法不被接受**，本版本只认 `∑ x ∈ s`。

## rep 2 — 把 `[Fintype α]` 放宽到 `[M.Finite]`（2026-12-05）

文件 `MatroidWeightFinite.lean`，114 行 / 32 代码行，四条陈述，`EXIT=0`。

### 为什么这不是「换个假设」

`[Fintype α]` 说整个类型有限；`[M.Finite]` 只说地面集 `M.E` 有限。后者允许 `α` 无限、
拟阵活在一个有限子集上——那才是数学定理真正需要的假设。反向蕴含机器验了：
`finite_of_fintype`（`[Fintype α] → [M.Finite]`，走 `Finite.of_fintype` + `finite_of_finite`），
所以 rep 1 是 rep 2 的特例，不是反过来。

### 放宽后断掉的三个地方

1. **`Set.toFinset` 失效**（要 `[Fintype ↑B]`）。替代品是
   `Set.Finite.toFinset (h : B.Finite) : Finset α`（`Data/Set/Finite/Basic.lean:75`）——
   它不索取实例，而是**自己用选择公理造一个**。代价：定义里带一个有限性证明。
2. **一般子集的 `Finite` 不再免费**。但**基**可以白拿：`IsBase.finite [M.RankFinite]`
   （`Basic.lean:443`），而 `[M.Finite] → [M.RankFinite]` 就是实例 `rankFinite_of_finite`
   （`Basic.lean:255`）。区分很重要：基免费，任意 `X : Set α` 仍要 `M.set_finite X (X ⊆ M.E)`。
3. **证明项污染陈述**。若写成 `∃ B, M.IsBase B ∧ ∀ B', …`，每个 `weight` 都要自带证明，
   不等式被埋进证明项里。改用基的子类型 `{B // M.IsBase B}` 就干净了——Mathlib 连
   `Nonempty {B // M.IsBase B}` 都备好了（`Basic.lean:217`）。这个换法**不改语义**，
   并由 `subtype_form_iff` 显式陈述（左：子类型量化；右：显式 `IsBase` 假设），
   而不是靠读者相信。

### 表面语法的两处不对称（撞了才知道）

- `∀ x (h : p x), …` 可以解析；`∃ x (h : p x), …` **不行**，报 `unexpected token '('`。
  必须写成 `∃ x, ∃ h : p x, …`。
- 紧跟其后的 `∀ B' (hB' : M.IsBase B')` 会报 `Failed to infer type of binder B'`——
  `B'` 的类型无法单从 `M.IsBase B'` 反推。必须写 `∀ (B' : Set α) (hB' : …)`。

两条都是**只有写才会撞到**的类型：签名读起来完全正常。

### 还是没做的

贪心算法本身（排序 + fold + 接受保持独立的元素）仍未定义，所以「贪心最优性」目前只有
三分之二：有「最大权基存在」，有「交换条件 ⇒ 全局最优」，缺「贪心输出满足交换条件」。
这是 rep 3。

## rep 3 — 把贪心算法本身写出来（2026-12-05）

文件 `MatroidGreedy.lean`，109 行 / 23 代码行，四条陈述，`EXIT=0`。

前两个 rep 只说了「最大权基存在」和「交换条件 ⇒ 全局最优」，**都没有定义算法**。
「贪心最优」是关于一个程序的陈述，只证最优基存在、不定义程序，等于没说这句话——
这正是审计仓在别人项目里找的那类缺口，只不过这次是从里面撞上的。

```lean
noncomputable def greedyStep (M : Matroid α) (s : Finset α) (e : α) : Finset α := by
  classical
  exact if M.Indep (↑(insert e s) : Set α) then insert e s else s

noncomputable def greedy (M : Matroid α) (l : List α) : Finset α :=
  l.foldl (greedyStep M) ∅
```

### 关键取舍：排序不进定义

排序若写进 `greedy`，就要用 `Finset.sort`，它索取 `[IsTrans] [Std.Antisymm] [Std.Total]`；
而 `fun a b => w b ≤ w a` **不满足反称性**——等权时两个方向都成立。修补要引入 `α` 上的
tie-break 序，那是数学没要求的东西。于是把排序做成**定理的假设**：
`l.Pairwise (fun a b => w b ≤ w a)`，恰好只要这一点。

### 四条，以及每条的假设都是最小集

| 定理 | 假设 | 说明 |
|---|---|---|
| `greedy_indep` | 无 | 每一步只在保持独立时加入，`∅` 独立 |
| `greedy_subset_ground` | 无 | 独立性蕴含 ⊆ `M.E`（`Indep.subset_ground:554`），域外元素根本加不进来 |
| `greedy_isBase` | 只要覆盖 `∀ e ∈ M.E, e ∈ l` | **不要排序**（任意顺序都得到基），**不要 `[M.Finite]`**（`hcover` 已迫使 `M.E` 有限） |
| `greedy_maxWeight` | 覆盖 + 排序 + 基证明 | 贪心最优 |

两处是自我修正，写下来当记录：

1. `greedy_subset_ground` 初稿带了 `hl : ∀ e ∈ l, e ∈ M.E`——**多余的**，它其实是
   `greedy_indep` 的直接推论。不能失败的假设读起来像保险，实际是噪声。
2. `greedy_isBase` 初稿带了排序与 `[M.Finite]`——都是照抄最优性定理的假设表。
   去掉后陈述更强。**定义上挂的假设不会自动属于关于它的每条定理**。

### 一条差点写错的陈述

想加「贪心输出在**所有独立集**中权最大」。这是**假的**（负权下）：uniform rank-1 于
`{a,b}`，`w a = w b = -1`，贪心返回权 -1 的基，而 `∅` 独立且权 0。
所有基等势，才是基版本对任意权为真的原因。写下去会得到一条假定理和一个谁也填不上的
`sorry`——审计问的「这是不是那句该说的话」，先得用在自己的草稿上。

### 环境侧

`check.sh` 改了两处：`lean` 不加 `-o` 不产 olean（所以 rep 3 无法 `import` rep 2），
现按文件产出 `<name>.olean`；`LEAN_PATH` 前置 gym 目录本身，使同目录 import 可解析。
oleans 已被根 `.gitignore` 排除。

## rep 5 — 第一条证明（2026-12-05）

跳过 rep 4（假设收紧），因为**真正的必要性只能由证明失败来证明**：rep 4 想问
「`[DecidableEq α]` 是否必要」，而在没写过证明之前，任何答案都只是口味。

### 证了四条

| 声明 | 行数 | 用什么 |
|---|---|---|
| `weight_congr`（rep 2） | 1 | `Subsingleton.elim`（proof irrelevance） |
| `indep_foldl`（新增） | 10 | 对 `List` 归纳 + `split_ifs` |
| `greedy_indep`（rep 3） | 1 | `simpa [greedy] using indep_foldl M l ∅ (by simp)` |
| `greedy_subset_ground`（rep 3） | 1 | `(greedy_indep M l).subset_ground` |

```lean
theorem indep_foldl (M : Matroid α) (l : List α) :
    ∀ s : Finset α, M.Indep (↑s : Set α) → M.Indep (↑(l.foldl (greedyStep M) s) : Set α) := by
  induction l with
  | nil => intro s hs; simpa using hs
  | cons e l ih =>
    intro s hs
    simp only [List.foldl_cons]
    apply ih
    unfold greedyStep
    split_ifs with h
    · exact h
    · exact hs
```

### 三件证明才会教的事

1. **`foldl` 的不变式必须对任意起始状态陈述。** 只想 `∅` 出发，归纳假设在
   `s = insert e s` 处用不上。这是 `indep_foldl` 存在的唯一理由，也是 `foldl` 类证明的
   经典卡点。
2. **`↑(∅ : Finset α)` 与 `∅ : Set α` 不是定义相等的。** `M.empty_indep : M.Indep ∅`
   直接传给要求 `M.Indep ↑∅` 的位置会报 `Application type mismatch`，需要一次 `simp`。
   一句话的强制转换，但陈述里永远看不到、证明里永远出现——这就是 rep 5 与 rep 1–3
   的差别所在。
3. **写下的自我修正是可以被机器验证的。** rep 3 里我说「`hl` 多余，它是
   `greedy_indep` 的推论」——当时只是判断，现在是 `exact (greedy_indep M l).subset_ground`
   一行。**主张与证据分开了**，这也顺手把新判据（见上）立了起来。

### rep 5 结束时的剩余

| 文件 | 剩余 |
|---|---|
| `MatroidWeight.lean` | 2（`exists_isBase_maxWeight`、`isMaxWeight_of_exchange`） |
| `MatroidWeightFinite.lean` | 3（放宽版两条 + `subtype_form_iff`） |
| `MatroidGreedy.lean` | 2（`greedy_isBase`、`greedy_maxWeight`） |

`greedy_maxWeight` 是这套里真正的硬骨头（基交换 + 排序论证），预计不是一两小时。

## rep 6 — `greedy_isBase`：第一条需要数学想法的证明（2026-12-05）

`MatroidGreedy.lean` 里 `greedy_isBase` 的 `sorry` 换成证明，**新增 5 条引理 + 1 条泛型归纳**，
`sorry` 从 7 条降到 6 条。整个文件 `EXIT=0`，只剩 `greedy_maxWeight` 一条 `sorry`。

### 三条候选路线，选闭包

| 引理 | 位置 | 判断 |
|---|---|---|
| `isBase_iff_maximal_indep` | `Basic.lean:627` | 要说「极大」——需要论证「再加任何元素就相关」，正是 `closure` 能免掉的那一步 |
| `Indep.isBase_of_spanning` | `Closure.lean:911` | 先证 `Spanning`，等价于 `M.E ⊆ M.closure I`，绕一圈 |
| `Indep.isBase_iff_ground_subset_closure` | `Closure.lean:457` | **选它**：只要 `M.Indep I` + `M.E ⊆ M.closure I`，且**无任何有限性要求** |

### 证明的数学内核（这一段才是 rep 6 的产出）

贪心为什么返回基？因为**被拒绝的元素落在拒绝它的那个状态的闭包里**。

`e` 来了，若 `insert e s` 仍独立就加进来（`e` 在状态里）；否则 `s` 独立而 `insert e s` 不独立，
这正是 `e ∈ M.closure s`（`Indep.mem_closure_iff`，`Closure.lean:367`）。再加上**状态从不缩小**，
末态的闭包就包含了所有中间状态的闭包，于是每个地面元素都在末态闭包里。
极大性论证要达到同一结论，还得处理「地面集是否有限」；闭包写法不用。

### 六条新声明

| 声明 | 作用 |
|---|---|
| `greedyStep_pos` / `greedyStep_neg` | 把 `ite` 的两个分支变成等式，供 `rw` |
| `greedyStep_subset` | 状态从不缩小 |
| `greedyStep_indep` | 步进保持独立 |
| `greedyStep_mem_closure` | 承重：读过的地面元素落在新状态的闭包里 |
| `foldl_closure` | 泛型后缀不变式：`∀ l s, Indep ↑s → ↑s ⊆ closure ↑(foldl f s) ∧ ∀ e ∈ l, e ∈ E → e ∈ closure ↑(foldl f s)` |

**为什么要把步进函数的三条性质单独抽出来**：`greedyStep` 的体是一个 `ite`，在归约目标里它坐在
`foldl` 的**参数位置**上。直接 `unfold` 会把 fold 函数一起展开，`split_ifs` 于是重写整个 fold，
而不是只重写状态。把 case split 关进这三个引理里，展开就只发生在无害的位置。

### 四件只有写证明才会撞到的事

1. **`split_ifs` 会读局部上下文，自动消掉不可能的支。** 上下文里有 `h : c` 时，
   `split_ifs with h'` 会报 `unused name: h'`，随后第二个 bullet 报 `No goals to be solved`——
   因为 `¬c` 那一支已被 `h` 关掉。正确写法是 `split_ifs` 后只剩一个 `rfl`。
   rep 5 的 `indep_foldl` 里 `with h` 能用，是因为那里两条支都需要。
2. **`↑(insert e s) : Set α` 上的 `rcases` 会失败**，报 `Quot.lift ... is not an inductive datatype`。
   得先 `simp only [Finset.mem_coe, Finset.mem_insert] at hx`，把成员关系推到 `Finset` 层。
3. **`rcases … with rfl | _` 消掉的是哪一个变量不由你决定。** 在 `e = a` 上，它把 `a` 消掉、
   留下 `e`，于是分支里写 `hstep_mem s a` 会报 `Unknown identifier a`。这不是笔误，是
   `rfl` 模式的替换方向问题——陈述里永远看不出来。
4. **linter 会替你证伪「假设多余」这类断言。** `foldl_closure` 触发
   `automatically included section variable(s) unused`，说明这条泛型归纳**不需要** `[DecidableEq α]`。
   加上 `omit [DecidableEq α] in` 后，签名里就写着「可判定性只属于 `greedyStep` 的 `Finset.insert`，
   不属于 folding」。这正是 rep 5 立下的证伪判据想要的那种证据：不是我说它多余，是编译器说的。

### 一处顺序细节

`omit … in` 必须写在 docstring **之前**，否则 docstring 挂不到声明上，报
`unexpected token 'omit'; expected 'lemma'`。

### 这一节顺带落实的两件事

- rep 3 里 `greedy_isBase` 的 docstring 声称「不要 `[M.Finite]`、不要排序」。现在这句话有机器证据：
  `foldl_closure` 两条假设都没有，`greedy_isBase` 从它继承。**prose 断言变成了类型签名。**
- `greedy_maxWeight` 的证明路线已写进它的 docstring，并标注 **not attempted**；其中三处 API
  已查实（`restrict_indep_iff : (M ↾ R).Indep I ↔ M.Indep I ∧ I ⊆ R` 在 `Minor/Restrict.lean:127`；
  `Pairwise.rel_get_of_lt` 在 `Data/List/Pairwise.lean:141`，正好给出「靠前的元素权更大」）。
  未查的是 rank 记账，以及「扫描 k 步后的状态」怎么命名——`greedy` 是单个 `foldl`，
  只能写成 `greedy M (l.take k)`，归纳要处理 `take (k+1)` 与 `take k` 的关系。

## 阶梯

| rep | 内容 | 状态 / 为什么放后面 |
|---|---|---|
| 4 | 收紧假设集：哪些 `[DecidableEq]`、`[Fintype]` 是真正必要的 | 推迟——只有证明失败才能说明必要性。`foldl_closure` 的 `omit` 已给出一个样本：泛型归纳不需要 `[DecidableEq]`，`greedyStep` 需要 |
| 6 | 证 `greedy_isBase` | **已完成**（rep 6，走闭包路线） |
| 7 | 证 `greedy_maxWeight` | 最硬：基交换 + 排序归纳。路线已写进 `greedy_maxWeight` 的 docstring（标注 not attempted），三处 API 已查实，卡点是「扫描 k 步后的状态」如何命名 |
| 8 | 证 rep 1/2 的四条 `sorry`（`exists_isBase_maxWeight`、`isMaxWeight_of_exchange`、放宽版两条、`subtype_form_iff`） | 最有价值的是 `isMaxWeight_of_exchange`（局部最优 ⇒ 全局最优），它是 rep 1 留下的数学内核；也可能被 rep 7 直接绕开而变得多余——先看 rep 7 |
