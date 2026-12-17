# BLMS v0.3：IBLP 坏图案与条件性良序证明

Basic Laver Matrix System (BLMS) is an ordinal-notation experiment inspired by IBLP and the Bashicu Matrix System. This repository records an **IBLP bad pattern** (missing ancestor image), its BLMS replay, and a **conditional well-ordering proof draft** for an initial segment below I040. It does not prove all of I040 well-ordered or identify its order type with |Z₄|.

## IBLP 坏图案（IBLP bad pattern / missing ancestor image）

[hzyhhzy 的原始记录：按图案序最小的标准坏图案](https://github.com/hzyhhzy/laver-table-results/blob/d736642700645d84b608f9cf264a91f80889d543/iblp/minimum/README.zh-CN.md) 给出一个 65 行的 IBLP 例子。原规则从第 5 行开始复制，但第一行就要引用未被映射的旧点 4。BLMS 在对应的 65 列输入选择第 4 列为切点，先复制旧点 4，不用为此例添加特例或少借。这个对照不表示两套展开逐步相同，也不表示修复保持整个序型。

## 文件与复现

- [BLMS v0.3 展开器 JS](BLMS-v0.3.ne-rewritten.js)：可导入 [NE-rewritten](https://smilelee-lyx.github.io/ne-rewritten/) 的「自定义记号」。本地自检：`node BLMS-v0.3.ne-rewritten.js`。
- [BLMS v0.3 良序研究稿](BLMS-v0.3-relay.zh-CN.md)：第 16 节列出假设 (H)，第 72 节复现真实借取缺额，第 91 节给出 `E37` 以下的条件性纸面论证。后续各节记录新边界的障碍和受限终止结果。

将下面一行输入 BLMS v0.3 展开器，可复现对应的 65 列项；末尾再加 `[2]`，得到 155 列。

~~~text
I040[0][1][2][0^3][2][0^4][3][1^3][2][0^17][2][1^2][2][0^26][1^109][2][1^13]
~~~

也可以在 Node 中运行 `node reproduce.js`：检查该例的切点、旧 4 的新位置，以及旧 5 的副本确实引用了这个位置。

**证明状态：** 这是研究快照。第 91 节的良序论证依赖 (H) 和文中列出的待复核引理，尚未形式化。脚本自检和有限重放不构成良序证明。完整 I040、|Z₄| 与 |Zω| 的标定均未解决。
