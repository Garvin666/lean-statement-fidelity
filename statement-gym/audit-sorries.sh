#!/usr/bin/env bash
# 声明的 `sorry` —— 把 README 里那句「2 条 sorry 按设计保留」变成可执行检查。
#
# 规则：只有 rep 1 的练习文件 `MatroidWeight.lean` 可以留 `sorry`，且必须正好两条
# （那两条是「陈述先于证明」的记录，填掉就没了）。其余任何文件出现 `sorry` 都算欠账。
# 这个脚本存在的理由和审计仓的判据一样：一条主张要么有命令 + 真实输出，要么不算数。
set -u
cd "$(dirname "$0")" || exit 2

status=0
for f in *.lean; do
  n=$(grep -cE '^[[:space:]]*sorry[[:space:]]*$' "$f" || true)
  want=0
  [ "$f" = "MatroidWeight.lean" ] && want=2
  if [ "$n" -eq "$want" ]; then
    echo "PASS  $f  $n sorry（允许 $want）"
  else
    echo "FAIL  $f  $n sorry（允许 $want）"
    status=1
  fi
done
exit $status
