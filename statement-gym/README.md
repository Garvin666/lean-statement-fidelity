# statement-gym

前四个 rep 只练「写陈述」，不练证明。**rep 5 起跨过这条线**——不是放弃 gym 的定位，而是承认
陈述层的练习已经做到头：`greedy_indep` 的第一条证明反过来检验了前几个 rep 的假设是否真的需要。
rep 6 证了 `greedy_isBase`，第一条需要数学想法（而不只是强制转换）的证明。
rep 7 证了 `greedy_maxWeight`，`MatroidGreedy.lean` 至此 **0 `sorry` / 0 warning**。
rep 8 证了 rep 2 的 `exists_isBase_maxWeight` 与 `subtype_form_iff`。
rep 9 证了 `isMaxWeight_of_exchange` 的**必要方向**，并把充分方向**归约到 Brualdi 对称交换**。
rep 10 把这个 Mathlib 没有的 Brualdi 定理证了出来，`isMaxWeight_of_exchange` 随之闭合。
rep 11 把 rep 10 那句「有限性属于 `weight`」从断言变成检查：`[M.Finite]` 换成 `[M.RankFinite]`，
证明照样过，且 `RankFinite` 严格弱于 `Finite`。
rep 12 把 rep 11 自己留下的「未验证」标签撕掉：`[M.RankFinite]` 下的最大权基定理**是假的**，
反例在 `MatroidWeightCounterexample.lean` 里 Lean 证过（`uniformOne` + `rampWeight`）。

当前状态：34 条声明（32 条已证 / 2 条 `sorry`）、7 个定义、六个文件全部 `EXIT=0`、699 行有效代码。
2 条 `sorry` 全在 rep 1——那个文件练的是**写陈述**，`sorry` 是设计的一部分，不是欠账，
由 `audit-sorries.sh` 守着（别处出现一条就 `EXIT=1`）。
其余全部机器验证；`SymmExchange.lean` 补的是一条 Mathlib 里没有的定理，
`MatroidWeightCounterexample.lean` 建的是一个 Mathlib 里没有的拟阵。

> 早先写的「33 条定理/引理」是 `grep -o theorem` 数出来的，把 docstring 里提到 `theorem`
> 的行也算了进去。rep 8 重数一遍，按行首声明关键字统计，是 25。数字改小不是删了东西。
> rep 10 撞到同一类错误的第二种形态：docstring 里**以 `theorem` 开头的折行散文**也会被
> `grep -c` 算成声明（三个文件各有一处），已把这三行改写。现在的 28 是「去掉注释后的第 0 列
> 声明关键字」数，脚本与 `grep` 两种数法首次一致。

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
bash statement-gym/check.sh statement-gym/SymmExchange.lean          # rep 10；gym 内无依赖
bash statement-gym/check.sh statement-gym/MatroidWeight.lean
bash statement-gym/check.sh statement-gym/MatroidWeightFinite.lean   # import SymmExchange
bash statement-gym/check.sh statement-gym/MatroidGreedy.lean
bash statement-gym/check.sh statement-gym/MatroidWeightRankFinite.lean  # rep 11；import MatroidWeightFinite
bash statement-gym/check.sh statement-gym/MatroidWeightCounterexample.lean  # rep 12；import MatroidWeightRankFinite
bash statement-gym/audit-sorries.sh                                  # 声明的 `sorry` 审计
```

原理：手工拼 `LEAN_PATH`，指向 `formal-math/isp-hilbert-spaces` 已构建好的 Mathlib 闭包
（Lean `v4.34.1` + mathlib `d13f23b7`，WSL 侧 `cache get` 过、Windows 侧源码构建过）。
`lake env lean` 在此环境返回空 `LEAN_PATH`（Lake 5 的 Windows 路径 bug），所以不能用。

脚本按文件产出 `.olean`（`lean` 默认不产），并把 gym 目录放进 `LEAN_PATH`——这是
rep 3 能 `import MatroidWeightFinite` 的原因。oleans 不入库。

rep 10 起 `MatroidWeightFinite.lean` 会 `import SymmExchange`（跨文件，不再是 import Mathlib）。
`check.sh` 因此加了一段**gym 内 import 的预编译**：否则在新克隆上单编一个文件会报
`unknown module SymmExchange`——那是个和被测文件无关的失败。

rep 12 又把这条预编译推到第二代：新文件 import `MatroidWeightRankFinite`，后者 import
`MatroidWeightFinite`，再后者 import `SymmExchange`。原来那段只解析**直接** import，
于是它会先编中间那个文件、再因为它的依赖还没有 olean 而死在
`unknown module prefix 'MatroidWeightFinite'`——一个和被测文件隔了两层的失败。
改成深度优先递归（`build_deps`）后，`check.sh <新文件>` 在新克隆上一次通过。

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

## rep 7 — `greedy_maxWeight`：前缀归纳（2026-12-05）

`MatroidGreedy.lean` 里最后一条 `sorry` 换成证明，新增 **6 条声明**。该文件现在
**0 `sorry` / 0 warning**——贪心的定义、返回基、最优，全部机器验证。

### 不变式，以及它为什么对着 `|G k|` 说

按前缀归纳。写 `G k := greedy M (l.take k)`、`P k := {a | a ∈ l.take k}`，要证：

> 对任意 `I ⊆ P k` 独立，若 `I.card = (G k).card`，则 `∑ I ≤ ∑ (G k)`。

`k = l.length` 时 `l.take l.length = l`，而 `M.E ⊆ l`，取 `I = B'.toFinset` 即得主定理。
主定理的证明只有 20 行，全部工作量在前缀不变式里。

**基数那一项对着 `(G k).card` 而不是 `r (P k)`，是本轮唯一的设计决定。** 两者相等
（`greedy_take_isBase` 说 `G k` 是限制的基，所有基等基数），但对着 `G k` 说就不必引入
rank —— `Rank/` 整个目录没有进开发。

### 四个分支

| `l[k]` | `e ∈ G k` | 处理 |
|---|---|---|
| 接受 | 是 | `G` 不变（`insert e G k = G k`），直接归纳 |
| 接受 | 否 | 竞争者含 `l[k]` → 两边同时 `erase`，落回归纳假设；不含 → 它是 `P k` 里 `(G k).card + 1` 元的独立集，`ncard_le_ncard_of_isBase` 判死 |
| 拒绝 | — | 不含 `l[k]` → 直接归纳；含 `l[k]` → 交换 |

交换那支是**唯一**用到 `hsorted` 的地方：`Indep.exists_insert_of_not_isBase` 从 `G k`
里给出一个 `f` 把 `l[k]` 顶掉，而 `w (l[k]) ≤ w f` 因为 `f` 在列表里更靠前
（`List.pairwise_append` 的第三项给出「前段的每个元素都重于后段」）。这也解释了
`hsorted` 为什么不能删：没有它，被拒的元素可能比已选的更重。

### 一条被机器否掉的担心：`l.Nodup` 不需要

事先担心重复元素会毁掉基数记账（`insert e G k = G k` 时 `card` 不涨）。实际没有：
竞争者那一侧用 `I.erase e`，它按定义不含 `e`，所以 `I.erase e ⊆ P k` 照样成立；
权那一侧当 `f = e` 时 `w e ≤ w f` 退化为自反。**允许重复不花任何代价。**

这与 rep 3 的判断一致（当时说 `hcover` 故意允许重复），但那时是设计意图，现在是一条
能编译的证明。

### 五件只有写证明才会撞到的事

1. **`List` 不能 coercion 到 `Set α`**，`Finset` 可以。`(l.take k : Set α)` 直接报
   type mismatch，只能写 `{a | a ∈ l.take k}`。整轮里所有「前缀」都以 set-builder 出现。
2. **`omega` 与 `linarith` 不在默认导入里**，要 `import Mathlib.Tactic`。
3. **`exact absurd rfl heI` 是错的**：`rcases h with h | rfl` 里 `rfl` 消掉哪个变量不由人
   控制。rep 6 已经记过一次，这轮又撞——说明这类记录不看第二遍就没用。正确写法是
   `rcases ... with h | h`，然后 `rw [h] at ha`。
4. **`Set.ncard_coe_finset` 是小写 `f`**，而且用 `simpa` 转 `(↑I \ {e}).ncard` 会失败：
   `simp` 会先用 `Finset.coe_erase` 把 `↑(I.erase e)` 展成 `↑I \ {e}`，这时
   `ncard_coe_finset` 的模式就不匹配了。正确做法是先 `rw`，别 `simp`。
5. **`Finset.insert` 与 `Set.insert` 差一层 coercion**：`M.Indep (insert f ↑s)` 与
   `M.Indep ↑(insert f s)` 不是同一个类型，要 `simpa [Finset.coe_insert]`。

### 判据又改了，这次写清适用范围

rep 7 新增 6 条声明、约 130 行有效代码，`MatroidGreedy.lean` 从 106 行涨到 349 行。
按 rep 6 定的「证明体各 ≤ 15 行」，`greedy_take_optimal` 的证明体是 **170 行**，超了
一个数量级。

不辩护成「符合判据」。事实是：**15 行那条判据只对「证一条已经想清楚的引理」有效，
对「第一次把一个算法的最优性想清楚」无效。** 170 行里是 4 个分支 × 各约 4 个子步骤，
每步都要单独记账；拆成 4 条引理只会让每条都多一层 `I ⊆ P k` 的搬运。

所以判据再改一次，并写清适用范围：

> **证明体长度不设上限，但每个 `have` 必须能一句话说出它在证什么。**
> 说不出来的那一段，就是还没想清楚的那一段。

这条比行数难执行，但它约束的是对的东西。

### 顺带的结论：rep 1 的 `isMaxWeight_of_exchange` 被绕开了

`greedy_maxWeight` 的证明链是 `greedy_take_optimal` → `greedy_take_isBase` →
`foldl_closure` → `greedyStep_mem_closure`，**没有一步经过 `MatroidWeightFinite`**。
所以 rep 1 留的那条「单点交换 ⟹ 全局最优」不再是通往任何东西的中间步骤。

没有删。`MatroidWeightFinite.lean` 里加了标注：陈述仍是真的，但**用途**没了。
它也不能由 `greedy_maxWeight` 反推——贪心给出的是一个特定的最优基，而那条定理的出发点
是**任意**一个交换局部最优的基。

这件事本身是个样本：**先写的辅助定理，可能被后来的正路证明证成「多余」**。与「被证伪」
不同——它没错，只是不再承重。

## rep 8 — `exists_isBase_maxWeight`：在候选集上取极值（2026-12-05）

走 **B 路**：不排序，在所有基组成的有限候选集上取最大权。`MatroidWeightFinite.lean` 里
`exists_isBase_maxWeight` 与 `subtype_form_iff` 两条 `sorry` 换成证明，该文件只剩
`isMaxWeight_of_exchange` 一条；rep 1 的两条按设计仍是 `sorry`。

### 证明三步

1. 把地面集做成 finset `E`，取 `E.powerset.filter (fun C => M.IsBase ↑C)`——每个基都在里面；
2. `Finset.exists_max_image` 取权最大的候选 `B`；
3. 反向：任意基 `B'` 经 `B'.finite.toFinset` 落进候选集，极值性给出 `∑ B' ≤ ∑ B`。

### 四件只有写才会撞到的事

1. **`M.E.toFinset` 不存在；`M.ground_finite.toFinset` 存在，但不能直接 `rw`。**
   目标里每一处 `M.E` 都坐在 `M.ground_finite.toFinset` 的隐式参数位上，
   `rw [← M.ground_finite.coe_toFinset]` 报 `motive is not type correct`——抽象掉 `M.E` 后
   那个 `Finite` 证明项不再 typecheck。解法不是换引理，而是**先 `set E := M.ground_finite.toFinset`**，
   让 `E` 成为不透明的局部定义。错误信息里的 `⋯.toFinset` 就是线索：那一项不是自由变量。
2. **`Finset.exists_max_image` 不在 `Mathlib.Combinatorics.Matroid.Basic` 的闭包里**，
   要 `import Mathlib.Data.Finset.Max`（`Data/Finset/Max.lean:387`）。import 了拟阵不等于
   有了序的极值——这是模块划分的常识，但只有在缺的时候才看得见。
3. **候选集的元素是 `Finset α`，不是 `Set α`。** `Finset.powerset` 的类型决定了这一点，
   于是以 `Set α` 形态进来的基必须 `B'.finite.toFinset` 才能套用极值性，事后用
   `Set.Finite.coe_toFinset` 转回去。**编码形态决定证明里的来回搬运**，两个方向都得写出来。
4. **`subtype_form_iff` 不需要任何 `rw`。** `baseWeight M w ⟨B, hB⟩` 与 `weight w hB.finite`
   定义相等，所以两个 `∃` 形式只差把配对拆开的位置，`exact ⟨fun ⟨⟨B,hB⟩, h⟩ => …, fun ⟨B,hB,h⟩ => …⟩`
   一次过。这比「两者等价」更强：它们是**同一个命题**，只是绑定位置不同——`subtype_form_iff`
   的 docstring 因此把「表现而非加强」这句话落到了定义相等上。

### 顺带：rep 7 给 rep 9 留的路线是错的

rep 7 说 `isMaxWeight_of_exchange` 「要证须直接走基交换公理」。rep 8 试了，不通：
`M.IsBase.exchange` 是**单向**的——从 `e ∈ B₁ \ B₂` 得到 `y ∈ B₂ \ B₁` 使
`insert y (B₁ \ {e})` 是基，即「加进来的元素来自第一个基，被换掉的元素在第二个基里存在性地选」。
而论证需要**同一个配对 `{e, f}` 的双向性**：既要有改进基 `insert f (B \ {e})`，
又要有仍然最优的 `insert e (B' \ {f})`。单向公理只给后者。

单向公理能拿下的是**权重两两不同**的情形：取对称差 `B Δ B'` 里最重的元素 `z`，它落在哪一边，
就从那一边往另一边换，严格变重，与假设冲突。**这一步未在 Lean 里验证**，写在 docstring 里并标注
`Unverified`，是 rep 9 的第一项。

卡住的是等权情形：`w y = w z` 同时兼容「`z` 最重」与假设，单向交换换不动任何东西。
补上它需要**对称交换定理**（Brualdi）——`grep -rn "Brualdi\|symmetric exchange" Mathlib/`
无命中，`Mathlib/Combinatorics/Matroid/` 下也没有任何引理能用同一个配对双向造基。
所以这条 `sorry` 不是缺三行 `simp`，是缺一条定理。这一条的记账方式因此和 rep 1–7 不同：
它记的不是「我还没证」，是「库还没有」。

## rep 9 — 必要方向证成，充分方向归约到 Brualdi（2026-12-05）

`MatroidWeightFinite.lean` 新增 3 条声明（文件 61 → 137 代码行），`EXIT=0`，`sorry` 计数不变
——因为这一轮没有填那条 `sorry`，而是**把它的缺口测准**。

| 声明 | 性质 | 内容 |
|---|---|---|
| `weight_insert_sdiff` | 证 | `weight (insert f (C \ {e})) = weight C - w e + w f` |
| `exchange_of_isMaxWeight` | 证 | 最大权 ⇒ 交换条件（原定理的**逆**） |
| `isMaxWeight_of_symmExchange` | 证 | 加上 Brualdi 对称交换作假设 ⇒ 原定理 |

### 为什么先证逆命题

原定理「交换条件 ⇒ 全局最优」需要交换公理；它的逆「全局最优 ⇒ 交换条件」**一条交换公理都不用**，
只要 `weight_insert_sdiff` 加极大性：`insert f (B \ {e})` 也是基，所以不比 `B` 重；把它的权
按定义写成 `weight B - w e + w f`，立刻得 `w f ≤ w e`。

也就是说：这条定理真正的内容**全在充分方向**。逆命题一行数学，正命题一条定理——这个不对称
本身就是结论。

### rep 8 那个「两两不同权重」的捷径是错的

rep 8 把「权重两两不同时可用单向交换证」标了 `Unverified`。rep 9 去验，**是假的**：

- `z` 取对称差 `B Δ B₀` 里最重的元素，`B₀` 最优。
- 若 `z ∈ B \ B₀`：把 `z` 换进 `B`，换出者更轻 ⇒ 违反假设。**这一半成立。**
- 若 `z ∈ B₀ \ B`：唯一可用的交换是把 `z` 换成 `B \ B₀` 里的元素，而它们都比 `z` 轻
  ⇒ 换出来的基**更轻**，什么都不违反。

失败点和等权情形**完全同一个**：单向公理只会朝一个方向换。所以「权重不同就能绕开」是错的，
不是「还没试」。

### 缺口现在是一个有名字的假设

`isMaxWeight_of_symmExchange` 把 Brualdi 对称交换直接写成参数：

```lean
(hsymm : ∀ ⦃A C : Set α⦄, M.IsBase A → M.IsBase C → ∀ a ∈ A \ C,
  ∃ b ∈ C \ A, M.IsBase (insert a (C \ {b})) ∧ M.IsBase (insert b (A \ {a})))
```

它与 Mathlib 的 `IsBase.exchange` 只差一个合取项：后者给 `A - a + b`，`hsymm` 还要 `C - b + a`
用**同一个 `b`**。给定 `hsymm`，原定理的证明是一段对 `(B₀ \ B).ncard` 的归纳：每步从
`B₀ \ B` 里换出一个元素，权不降、度量严格降。

三个分支：
1. `w b < w a`：`B - b + a` 是更重的基，直接违反假设；
2. `w a ≤ w b`：`B₀ - a + b` 仍是基且不更轻，度量降一，用归纳假设；
3. 度量归零：`B₀ ⊆ B`，两个基互相包含 ⇒ 相等，两边权相同（`weight_congr`）。

### 五件撞到的事

1. **`B*` 不是合法标识符。** Lean 的标识符不允许 `*`，`∀ (B* : Set α)` 报
   `unexpected token '*'; expected ')'`。改用 `B₀`（`₀` 允许，Mathlib 里 `x₀` 常见）。
   docstring 里写 `B*` 没问题——所以这个错误在注释里看不出来。
2. **`subst` 只吃一个假设名，不吃项。** `subst h.eq_of_subset_isBase B.2 hsub` 直接把解析器
   卡住。正确写法是先 `have heq : B₀ = B.1 := …`，再 `subst heq`。而且这里必须 `subst`——
   用 `rw [heq]` 会撞上同一个老问题：`B₀` 出现在 `hB₀.finite` 的隐式参数位上，
   `motive is not type correct`。
3. **`Set.ncard_sdiff_singleton_of_mem` 是 simp 引理，且对无限集也给对的答案**
   （`ncard` 对无限集是 0，`0 = 0 - 1` 仍成立），所以这里不必先证 `B₀ \ B` 有限，
   省掉一次 `Finite` 搬运。
4. **`Set.sdiff_eq_empty_iff_subset` 不存在**，名字是 `Set.sdiff_eq_empty`。
5. **`lt_or_le` 在本环境没有**（`rcases lt_or_le … with hlt | hle` 报 unknown identifier，
   随后 `rcases` 报 `not an inductive datatype`——第二个错误是第一个的连带，不是真问题）。
   改成 `by_cases hlt : w b < w a` + `have hle' : w a ≤ w b := not_lt.1 hlt`。

另外一处小的：`hcoe` 那步 `ext x; simp only [...]` 之后 `tauto` 报 `No goals to be solved`
——`Finset.mem_erase` 的合取次序正好和 `Set.mem_sdiff` 一致，`simp only` 自己就闭合了。

### 这一轮真正买到的

`weight_insert_sdiff` 是加权层一直缺的那条求和引理（rep 1–8 所有「这个交换更重」的说法
都只是 prose）。有了它，「更重」变成一个能加减的等式；没有它，充分方向的证明连第一行都写不下去。

## rep 10 — Brualdi 对称交换：Mathlib 的空白，59 行补上（2026-12-05）

新文件 `SymmExchange.lean`，一条定理 `exists_symmExchange`，`sorry` 为 0。`MatroidWeightFinite.lean`
`import` 它之后，`isMaxWeight_of_exchange` 的 `sorry` 一并消失——**整个 gym 的真欠账清零**。

```lean
theorem exists_symmExchange {M : Matroid α} {A C : Set α} (hA : M.IsBase A) (hC : M.IsBase C)
    {a : α} (ha : a ∈ A \ C) :
    ∃ b ∈ C \ A, M.IsBase (insert a (C \ {b})) ∧ M.IsBase (insert b (A \ {a}))
```

### 为什么比预想的便宜

rep 9 把缺口点名为「Mathlib 没有 Brualdi」，很容易读成「要造一套交替路径理论」。不是：
`fundCircuit` 那条路 Mathlib 已经铺到只剩最后一步。

| 需要的东西 | Mathlib 现成的 |
|---|---|
| 基本回路存在 | `IsBase.fundCircuit_isCircuit`（`Circuit.lean:272`） |
| 基本回路唯一 | `IsCircuit.eq_fundCircuit_of_subset`（`Circuit.lean:277`） |
| `b ∈ fundCircuit a C ↔ Indep (insert a C \ {b})` | `Indep.mem_fundCircuit_iff`（`Circuit.lean:262`） |
| 回路去掉一点，该点仍在闭包里 | `IsCircuit.mem_closure_sdiff_singleton_of_mem`（`Circuit.lean:363`） |
| 换一个元素仍是基 | `IsBase.exchange_base_of_notMem_closure`（`Closure.lean:448`） |

剩下的是**一个超平面论证**，五行数学：

1. `F := M.fundCircuit a C`：`a ∈ F`，且 `F \ {a} ⊆ C`；
2. `a ∉ M.closure (A \ {a})`——否则 `insert a (A \ {a}) = A` 相关；
3. 若 `F \ {a}` 落在该闭包里，`M.closure (F \ {a})` 也落在里面；但 `F` 是回路，`a ∈ M.closure (F \ {a})`，矛盾；
4. 于是有 `b ∈ F \ {a}` 落在闭包外。`insert b (A \ {a})` 由 `exchange_base_of_notMem_closure` 是基；
   `insert a (C \ {b})` 是基，因为 `Indep.mem_fundCircuit_iff` 说的恰好就是 `insert a C \ {b}` 独立，
   而它的闭包是全空间（`C` 张成，`b ∈ M.closure (C \ {b})`）。

### 结论：有限性属于 `weight`，不属于组合学

定理里**没有** `[M.Finite]`、没有 rank、没有归纳。`isMaxWeight_of_exchange` 的 `[M.Finite]`
是 `weight`（对 `Finset` 求和）的需要，不是拟阵论证的需要。这句话现在是类型签名。

这正好回答 rep 9 报告里留的「未决」：当时猜 `isMaxWeight_of_symmExchange` 可能只需
`[M.RankFinite]`。答案更彻底——**Brualdi 这一层什么有限性都不要**，`[M.Finite]` 只出现在加权层。

### 四件撞到的事

1. **`▸` 只朝等式的左边改写。** `h : a = b` 时 `h ▸ hbC`（`hbC : b ∈ C`）报
   `invalid ▸ notation`：它抽象的是 `a`，而 `b ∈ C` 里没有 `a`。要写 `h.symm ▸ hbC`。
   这不是笔误，是 `▸` 的方向语义——`Eq.rec` 消掉的是左边那个。
2. **lambda 的绑定变量类型可能推不出来。** `Set.insert_sdiff_singleton_comm (fun h => …) C` 里
   `h` 的类型是元变量：引理的 `a b` 是隐式的，本应从 lambda **之后**的参数（`C`）推出来，
   但 elaboration 在读 lambda 时还没有它们。先把 `a ≠ b` 单独 `have` 出来再传，问题消失。
3. **`insert_sdiff_singleton` / `insert_eq_of_mem` 在 `Set` 命名空间**
   （`Order/BooleanAlgebra/Set.lean:576`），裸写报 unknown identifier。
4. **`M.subset_closure` 的第三位是 autoParam**（`X ⊆ M.E` 的默认证明），不是被应用的成员。
   `M.subset_closure X hx` 会被读成「把 `hx` 当子集证明传」。必须写 `M.subset_closure X hX hx`。

### 两处结构性的后果

1. **`isMaxWeight_of_exchange` 必须搬到文件末尾。** 它原来在 `MatroidWeightFinite.lean`
   开头（rep 2 的第二节），现在依赖 `isMaxWeight_of_symmExchange`，而 Lean 没有前向声明。
   搬动本身没改陈述一个字——`git show` 里那条定理的签名一字未动。
2. **`check.sh` 要认 gym 内依赖。** 跨文件 `import` 让「单编一个文件」在新克隆上失败，
   且失败原因与被测文件无关。加了预编译（见「怎么编译」）。

### 一个可上游的观察（不做）

这条定理 Mathlib 里确实没有，且形态是 Mathlib 喜欢的（无有限性、一行签名）。但本仓的规矩是
上游 `anthropics/formal-math` **只读**、不开 issue、不提 PR，所以这里只记录、不提交。
要不要另找途径送上去，是仓库之外的决定——2026-12-05 定为「只记录」，
缺口描述与提交清单写在 `output/mathlib-缺库记录-拟阵对称交换.md`。

## rep 11 — `[M.Finite]` 是数学还是编码？换成 `[M.RankFinite]` 照样过（2026-12-05）

rep 10 的结论是一句断言：「有限性属于 `weight`，不属于组合学」。这句和本仓审别人时挑的毛病
是同一种——写在 docstring 里、没有机器检查。rep 11 把它变成检查：把 `[M.Finite]` 删到
`[M.RankFinite]`，看证明还过不过。

**过了，而且几乎是原文。** 新文件 `MatroidWeightRankFinite.lean`，4 条声明、73 行有效代码：

| 声明 | 内容 | 有效代码 |
|---|---|---|
| `rankFinite_not_imp_finite` | `loopyOn univ`：无限类型上唯一基是 `∅`，故 `RankFinite` 而非 `Finite` | 5 |
| `exchange_of_isMaxWeight_rankFinite` | 必要方向 | 8 |
| `isMaxWeight_of_symmExchange_rankFinite` | rep 9 的归纳，`[M.Finite] → [M.RankFinite]` | 48 |
| `isMaxWeight_of_exchange_rankFinite` | 充分方向，一行接 `exists_symmExchange` | 7 |

唯一的编辑是把 `baseWeight M w B` 换成 `weight w B.2.finite`——两者定义相等，换只是因为
`baseWeight` 的签名里钉着 `[M.Finite]`。归纳体逐行照抄，没有一处要重想。

**这比走转移论证更有说服力。** 若改用 `M ↾ (B ∪ B')` 把结论搬到有限限制上，那证明的是
「结论可以转移」；而照抄能过，说明**原证明文本本来就没用过 `M.E` 的有限性**——它只在基上
求和，基的有限性由 `IsBase.finite`（`Basic.lean:443`）从 `RankFinite` 直接给出。

**同一个假设在另一条定理里干的是另一件事。** `exists_isBase_maxWeight` 不能这样松：那里
`[M.Finite]` 不是在给目标函数定类型，而是在把候选集缩成有限的 `Finset`
（`Finset.exists_max_image` 要一个 `Finset` 当域）。`RankFinite` 下基可能无穷多，最大值未必
取到——无限地面集上秩 `n` 的均匀拟阵，权重从下方逼近 `1`，没有最重的基。**未验证**：反例是
写的，不是 Lean 证的。

于是 `[M.Finite]` 在这两条定理里第一次被分开记账：在充分方向上是**编码税**（可退，rep 11
已退），在存在性定理里是**数学内容**（不可退）。这是三态记账之外的第一个「同一个假设、两种
性质」的样本。

### 决定：rep 1 的两条 `sorry` 不回填

它们现在一桥可达（`finite_of_fintype` + rep 8/10 的定理），但填进去会抹掉「陈述先于证明」的
记录——那个文件的价值在于它是一条时间线，不是一份欠账清单。为了不让这个决定腐坏，新增
`audit-sorries.sh`：只允许 `MatroidWeight.lean` 有 `sorry` 且必须正好 2 条，其余任何文件
出现一条就 `EXIT=1`。正负两向都测过（负向：临时插一条 `sorry` → `FAIL`）。

## rep 12 — 反例：`[M.RankFinite]` 下的最大权基定理是假的（2026-12-05）

rep 11 以一个「未验证」收尾：说 `exists_isBase_maxWeight` 不能像充分方向那样松到
`[M.RankFinite]`，理由是那样基可能无穷多、`Finset.exists_max_image` 无从取极值。本仓审别人时
挑的毛病之一，正是「docstring 里的断言没有机器检查」；这条断言在自己家里也得同样对待。

**反例成立。** 新文件 `MatroidWeightCounterexample.lean`：

| 声明 | 内容 | 有效代码 |
|---|---|---|
| `weight_singleton` | `weight w (h : ({a} : Set α).Finite) = w a` | 5 |
| `rampWeight` | `k ↦ 1 - 1/(k+1)`：严格增、上界 `1`、取不到 `1` | 1 |
| `uniformOne` | `ℕ` 上的秩 1 均匀拟阵（基 = `ncard = 1` 的集合） | 14 |
| `uniformOne_rankFinite` | 它是 `RankFinite` | 2 |
| `exists_isBase_maxWeight_rankFinite_fails` | `[M.RankFinite]` 版的最大权基定理为假 | 26 |

主定理的论证只有一句：每条基都是单点集 `{a}`，权为 `rampWeight a < 1`；而 `{a+1}` 也是基，
权严格更大。所以没有最重的基。

### Mathlib 没有均匀拟阵，绕过去比造出来便宜

`grep -rn "def uniform" Mathlib/Combinatorics/Matroid/` 是空的；`Constructions.lean` 只有
`loopyOn`、`freeOn`、`uniqueBaseOn`。

入口是 `Matroid.ofExistsFiniteIsBase`（`IndepAxioms.lean:496`）——**直接给基谓词**，附上交换性、
一个有限基、基 ⊆ 地面集，产物按构造就是 `RankFinite`（`ofExistsFiniteIsBase_rankFinite`，`:515`）。
基谓词由我们钉死，于是「基的刻画」是定义相等的（`ofExistsFiniteIsBase_isBase`，`:511`，是 `rfl`），
不需要任何极大性论证。若改从 `IndepMatroid` 定义（独立集 = `encard ≤ 1`），就还得多证一条
maximality 公理——那才是真正费力的地方。

交换性只需一行数学：两条基都是单点集，被换掉的那个元素就是另一条基的全部，换完 `ncard` 仍是 `1`。

### 两件撞到的事

1. **`infer_instance` 找不到这个 `RankFinite` 实例**，`unfold uniformOne; infer_instance` 也不行，
   报 `synthInstanceFailed`。但把同一个实例**显式套用**
   （`Matroid.ofExistsFiniteIsBase_rankFinite Set.univ (fun B => B.ncard = 1) _ _ _`）就过。
   差别在类型类解析的匹配方式：它不会为了对齐实例头去展开 `uniformOne` 这个 def，而 elaborator
   在检查一个带洞的项与目标的 defeq 时会展开。这不是「实例缺失」，是「实例发现不到」。
2. **`hB : uniformOne.IsBase B` 可以直接当 `B.ncard = 1` 用**（`have hB1 : B.ncard = 1 := hB`），
   因为 `ofExistsFiniteIsBase_isBase` 是 `rfl`。这正是「用基谓词定义」买到的东西——若从独立集
   定义，这里就要先证一条 `IsBase ↔ ncard = 1`。

### 这条反例究竟证伪了什么

证伪的是**存在性方向**的 `[M.RankFinite]` 版本：`∃ B, ∀ B', weight B' ≤ weight B` 在
`uniformOne` 上不成立。它不证伪 rep 11 的 `exchange_of_isMaxWeight_rankFinite`——交换条件仍然
等价于**局部**最优；反例说明的是，当基集无穷、上确界取不到时，「没有改进的单次交换」严格弱于
「全局最大权」。这是关于**目标函数**的结论，不是关于交换公理的。

于是 rep 11 那句「同一个 `[M.Finite]`、两种性质」有了第二个方向的证据：在充分方向上它是编码税
（可退且已退），在存在性定理里它是数学内容（不可退——退了命题就假）。

## 阶梯

| rep | 内容 | 状态 / 为什么放后面 |
|---|---|---|
| 4 | 收紧假设集：哪些 `[DecidableEq]`、`[Fintype]` 是真正必要的 | **部分兑现**（rep 11）：`[M.Finite] → [M.RankFinite]` 是第一个「删掉它证明还过」的样本。剩下的 `[DecidableEq]` 仍要等一次删除失败才能说明必要性 |
| 6 | 证 `greedy_isBase` | **已完成**（rep 6，走闭包路线） |
| 7 | 证 `greedy_maxWeight` | **已完成**（rep 7，前缀归纳）。`MatroidGreedy.lean` 至此 0 `sorry` / 0 warning |
| 8 | 证 `exists_isBase_maxWeight`（rep 2 那条）+ `subtype_form_iff` | **已完成**（rep 8，走 B 路：候选集 `Finset.powerset.filter` + `Finset.exists_max_image`；`subtype_form_iff` 不需要 `rw`）。A 路（排序后调 `greedy_maxWeight`）不必再试 |
| 9 | 证 `isMaxWeight_of_exchange` | **已完成**（rep 9 归约 + rep 10 补上 Brualdi）。逆命题 `exchange_of_isMaxWeight` 在 rep 9 就已证，且一条交换公理都没用 |
| 10 | 证 Brualdi 对称交换（`A - a + b` 与 `B - b + a` 同时为基） | **已完成**（rep 10，`SymmExchange.lean`，59 行，无有限性假设）。路线不是交替路径，是 `fundCircuit` + 一个超平面论证 |
| 11 | `[M.Finite] → [M.RankFinite]`：把 rep 10 的断言变成检查 | **已完成**（`MatroidWeightRankFinite.lean`，4 条声明、73 行）。充分方向能退；存在性方向不能退，反例见 rep 12 |
| 12 | 把 rep 11 的「反例未验证」变成定理 | **已完成**（`MatroidWeightCounterexample.lean`，5 条声明、54 行）。自建 `uniformOne`（Mathlib 无均匀拟阵）+ `rampWeight`；`[M.RankFinite]` 版的最大权基定理被证伪 |
| 13 | 回填 rep 1 的两条 `sorry` | **决定：不做**。那两条是「陈述先于证明」的记录，不是欠账；`audit-sorries.sh` 把「允许 2 条」变成可执行检查，写成 PASS/FAIL 而不是散文 |
