//version3
//this version should have the nullNode type different for
//the mainNode and the little nodes

abstract sig mainLine{
	nextMainNode: lone mainNode+mainNullNode
}

sig mainNode extends mainLine {
	root: one littleLine,
	hasNodes: set littleNode,
	hasNullNode : one littleNullNode
}{one nextMainNode}


one sig mainNullNode extends mainLine{}{no nextMainNode}

abstract sig littleLine {nextLittleNode: lone littleNode+littleNullNode}

sig littleNode extends littleLine {}{one nextLittleNode}

sig littleNullNode extends littleLine {}{no nextLittleNode}

one sig mainRoot extends mainNode {}

fact {
	
	//mainLine is connected
	all k:mainLine | one r:mainRoot | k in r.*nextMainNode
	
	//hasNodes and hasNullNode properties
	all r: mainNode | one k: r.root | {r.hasNodes+ r.hasNullNode} = k.*nextLittleNode

	//a child can have exactly one parent
	all r: littleLine | all y:littleNode | 
		r in y.nextLittleNode implies r not in {littleNode - y}.nextLittleNode

	all m:littleLine | one r:mainNode | 
			m in r.hasNodes or m in r.hasNullNode

}
