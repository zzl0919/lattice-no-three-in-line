# Lean 复核薄层上界 63

定理 `Grid.SlabUpper.slab_upper_63` 使用与 60 点实例相同的三维整数点、长方体和叉积共线定义，对任意合法构造证明点数 ≤ 63。本目录保留最先完成的上界证明，便于快速复核。十种层型的完整排除和精确值 60 收录在[后续 Lean 证明](../SlabSAT60/README.md)。

```sh
python SlabSAT63/verify.py --lean /path/to/lean
```

脚本可单独运行。它会先编译 `Slab60.lean`、`SlabUpper.lean`，并在临时目录生成输入、证明证书和中间模块。若已经有这两个同版本的 `.olean`，可传 `--olean-dir /path/to/modules`。使用 Lean 4.19、自带的 CaDiCaL 和 Python 3.9 以上即可运行。

如果总数为 64，四个水平层都必须取到 16。每个水平层内，八行各自最多取两点，因此每行恰取两点；每列同理。只考虑高度 0、1、2。192 个布尔变量逐个表示相应格点是否入选。对每个共线三元组，加入“至少一个点没选”的子句。对每条长八的行或列，逐个略去一个位置，加入“其余七个位置至少有一个点被选”的子句。共得到 6,040 条子句。

`SATBridge.lean.in` 证明任意三个不同的已选点满足无共线条件，并从总数为 64 推出每行、每列恰有两点。`SATRules.lean.in` 把这两个结论转换成对每条子句的证明。`SATProof.lean.in` 检查输入的全部子句确属这两类，并调用 Lean 标准库的 LRAT 健全性定理，证明它们不能同时成立。两条结论合起来排除了 64 点。

公理检查列出 `propext`、`Classical.choice`、`Quot.sound` 和 `Lean.ofReduceBool`。最后一项对应 `native_decide` 的原生计算信任。CaDiCaL 输出的证书由 Lean 检查，临时文件会在运行结束后清理。
