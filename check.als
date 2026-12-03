abstract sig node { nextNode: lone node}
sig ordNode extends node {} {one nextNode}
one sig nullNode extends node {} {no nextNode}
fact {
	one p: node | all r: node | r in p.*nextNode
}
