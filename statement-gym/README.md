# statement-gym

只练「写陈述」，不练证明。每个 `theorem` 以 `sorry` 结尾，编译通过即完成。

存在的理由：研究纲领（根 `README.md` 第五节）认定 Phase 3 的卡点是能力方向从**读声明**换成**写声明**，
而 Phase 1/2 全程没有一次写过。所以把它提到 Phase 2 现在做——不等学会 tactic，因为写陈述不需要 tactic。

## 一条陈述的完成判据

- [ ] 编译通过，只有 `declaration uses 'sorry'` 警告
- [ ] 文件 ≤ 80 行
- [ ] 每个自定义定义有 docstring，说清数学含义（不是复述签名）
- [ ] 附一段「为什么这样陈述，而不是那样」——这段是类型学第五类的原料

## 怎么编译

```bash
bash statement-gym/check.sh statement-gym/MatroidWeight.lean
```

原理：手工拼 `LEAN_PATH`，指向 `formal-math/isp-hilbert-spaces` 已构建好的 Mathlib 闭包
（Lean `v4.34.1` + mathlib `d13f23b7`，WSL 侧 `cache get` 过、Windows 侧源码构建过）。
`lake env lean` 在此环境返回空 `LEAN_PATH`（Lake 5 的 Windows 路径 bug），所以不能用。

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

## 阶梯（未做）

| rep | 内容 | 为什么放后面 |
|---|---|---|
| 2 | 把 `[Fintype α]` 放宽到 `M.Finite` | 需要在 `weight` 里改用地基证明而非类型级 Fintype |
| 3 | 定义贪心算法（按权重降序 → 逐个尝试加入），陈述「贪心输出是最大权基」 | 要先有 rep 1 的两条做垫脚 |
| 4 | 收紧假设集：哪些 `[DecidableEq]`、`[Fintype]` 是真正必要的 | 需要前三条先能编译，才有得比较 |
