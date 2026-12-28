# 导出证明的来源

`trees.ndjson.gz` 是 `lean4export` 从 `Literal` 模块导出的 `Xu.sum_existence` 与 `Literal.question` 及其传递依赖的文本表示，以 `gzip -n -9` 压缩。文件包含本项目及 Lean、Std 和 Mathlib 等的声明、定义和证明，保留原始导出，不编辑证明数据。工具、依赖源码和二进制文件不在此目录。本文和说明中的第三方论文归原作者所有。

- 导出器 [lean4export](https://github.com/leanprover/lean4export/tree/d065b0009aed0520e9e99752847a33b337661690)，输出格式 3.1.0。
- [Lean 4.28.0](https://github.com/leanprover/lean4/tree/7e01a1bf5c70fc6167d49c345d3bf80596e9a79b)，[Mathlib v4.28.0](https://github.com/leanprover-community/mathlib4/tree/8f9d9cff6bd728b17a24e163c9402775d9e6a365)。来源和许可证归上游作者与项目贡献者。其他构建依赖的精确仓库、版本见 `../formal/lake-manifest.json`。为便于核查，`licenses/` 收入了 Lean、Mathlib 及清单内其他依赖的上游许可文件。未必每个构建依赖都贡献了逻辑声明。
- 原始文本共 48,767,101 字节，938,993 行。开头包括导出器版本和 Lean 提交号。解压后 SHA-256 为 `83af161e8d2b89e8ad1ead36d61020d18b96ebcb4e48f383d77bcc3415833fdf`。
- `../checks/audit_export.py` 读取元数据、统计选定记录并核对公理和目标名称。它不承担类型检查。真正的外部类型检查由 [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25) 执行。核验命令见主说明。
- `../checks/reject.py` 只在临时目录制造损坏的对照输入。原文件保持不变。
